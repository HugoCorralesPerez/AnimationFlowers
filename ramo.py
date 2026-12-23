#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ramo.py  ·  Un ramo de flores en ASCII, calculado en 3D con Python puro
═══════════════════════════════════════════════════════════════════════
    python3 ramo.py                         la animación completa
    python3 ramo.py --texto "Para Lucía"    cambia la dedicatoria del final
    python3 ramo.py --modo bloques          medios bloques en lugar de letras
    python3 ramo.py --video ramo.mp4        la guarda en vídeo (pide pygame y ffmpeg)

No hay vídeo de partida, ni imágenes, ni librerías que instalar: cada pétalo es
una superficie 3D que se gira, se ilumina y se ordena por profundidad en cada
fotograma. Después, Renderer.convert() busca para cada celda la letra cuya FORMA
más se parece a lo que hay debajo, y Renderer.draw() escribe solo lo que cambia.

Teclas:   q  salir     espacio  pausa     ← →  dos segundos atrás o adelante     r  repetir
"""
from __future__ import annotations

import argparse
import multiprocessing as mp
import os
import random
import shutil
import signal
import subprocess
import sys
import time
import unicodedata
import zlib
from array import array
from functools import lru_cache
from itertools import combinations
from math import atan2, cos, exp, hypot, pi, sin, sqrt
from operator import itemgetter

FPS = 30
TAU = 2 * pi


# ══════════════════════════════════════════════════════════════════════
#  1 · MATEMÁTICAS
# ══════════════════════════════════════════════════════════════════════
def limita(x, a=0.0, b=1.0):
    return a if x < a else b if x > b else x


def lerp(a, b, t):
    return a + (b - a) * t


def lerp3(p, q, t):
    return tuple(a + (b - a) * t for a, b in zip(p, q))


def suave(t):
    t = limita(t)
    return t * t * (3 - 2 * t)


def tramo(t, a, b):
    """0 antes de a, 1 después de b, lineal en medio"""
    return limita((t - a) / (b - a))


def rebote(t):
    """entra, se pasa un poco y vuelve"""
    t = limita(t) - 1
    return 1 + 2.5 * t * t * t + 1.5 * t * t


def clave(t, *k):
    """fotogramas clave (instante, valor) unidos por una cúbica monótona: ni frenazos ni rebotes"""
    if isinstance(k[0][1], tuple):
        return tuple(clave(t, *((ti, v[j]) for ti, v in k)) for j in range(len(k[0][1])))
    if t <= k[0][0]:
        return k[0][1]
    if t >= k[-1][0]:
        return k[-1][1]
    i = 0
    while k[i + 1][0] < t:
        i += 1

    def pendiente(j):
        if j == 0 or j == len(k) - 1:
            return 0.0
        d0 = (k[j][1] - k[j - 1][1]) / (k[j][0] - k[j - 1][0])
        d1 = (k[j + 1][1] - k[j][1]) / (k[j + 1][0] - k[j][0])
        return 0.0 if d0 * d1 <= 0 else 2 * d0 * d1 / (d0 + d1)

    (t0, a), (t1, b) = k[i], k[i + 1]
    h = t1 - t0
    u = (t - t0) / h
    u2, u3 = u * u, u * u * u
    return ((2 * u3 - 3 * u2 + 1) * a + (u3 - 2 * u2 + u) * h * pendiente(i)
            + (3 * u2 - 2 * u3) * b + (u3 - u2) * h * pendiente(i + 1))


def tabla(tab, x):
    """Catmull-Rom sobre una tabla [(x, v1, v2, …)] ordenada"""
    if x <= tab[0][0]:
        return tab[0][1:]
    if x >= tab[-1][0]:
        return tab[-1][1:]
    i = 0
    while tab[i + 1][0] < x:
        i += 1
    p1, p2 = tab[i], tab[i + 1]
    p0 = tab[i - 1] if i else p1
    p3 = tab[i + 2] if i + 2 < len(tab) else p2
    f = (x - p1[0]) / (p2[0] - p1[0])
    f2, f3 = f * f, f * f * f
    return tuple(.5 * (2 * b + (c - a) * f + (2 * a - 5 * b + 4 * c - d) * f2 + (3 * b - a - 3 * c + d) * f3)
                 for a, b, c, d in zip(p0[1:], p1[1:], p2[1:], p3[1:]))


def curva(ctrl, n):
    """n puntos sobre la curva suave que pasa por los puntos de control"""
    tab = [(i,) + tuple(p) for i, p in enumerate(ctrl)]
    m = len(ctrl) - 1
    return [tabla(tab, i / (n - 1) * m) for i in range(n)]


def giro(yaw=0.0, pitch=0.0, roll=0.0):
    """matriz de rotación: primero alrededor de Y, luego de X, luego de Z"""
    cy, sy, cp, sp, cr, sr = cos(yaw), sin(yaw), cos(pitch), sin(pitch), cos(roll), sin(roll)
    a, b, c = (cy, 0.0, sy), (sp * sy, cp, -sp * cy), (-cp * sy, sp, cp * cy)
    return (tuple(cr * p - sr * q for p, q in zip(a, b)), tuple(sr * p + cr * q for p, q in zip(a, b)), c)


def aplica(M, p):
    x, y, z = p
    return tuple(f[0] * x + f[1] * y + f[2] * z for f in M)


def unidad(x, y, z):
    n = sqrt(x * x + y * y + z * z) or 1.0
    return x / n, y / n, z / n


def cruz(a, b):
    return a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]


def orienta(d, spin=0.0):
    """matriz cuyo eje Y mira hacia d (para plantar cada flor mirando hacia fuera)"""
    d = unidad(*d)
    u = unidad(*cruz(d, (1, 0, 0) if abs(d[0]) < .9 else (0, 0, 1)))
    v = cruz(u, d)
    c, s = cos(spin), sin(spin)
    return tuple((u[i] * c + v[i] * s, d[i], v[i] * c - u[i] * s) for i in range(3))


IDENTIDAD = giro()


# ══════════════════════════════════════════════════════════════════════
#  2 · COLOR:  rampas de 64 tonos, de la sombra a la luz
# ══════════════════════════════════════════════════════════════════════
def rgb(h):
    return bytes(((h >> 16) & 255, (h >> 8) & 255, h & 255))


def rampa(*paradas):
    cols = [rgb(p) for p in paradas]
    out = []
    for i in range(64):
        p = i / 63 * (len(cols) - 1)
        k = min(int(p), len(cols) - 2)
        out.append(bytes(int(lerp(a, b, p - k) + .5) for a, b in zip(cols[k], cols[k + 1])))
    return out


def mezcla(r1, r2, t):
    return [bytes(int(lerp(x, y, t) + .5) for x, y in zip(a, b)) for a, b in zip(r1, r2)]


# las sombras tiran a vino o a azul y las luces a melocotón: así el color no se ensucia
ROJA = rampa(0x0a0104, 0x3a0310, 0x860a20, 0xc91232, 0xf22a44, 0xff6660, 0xffb09c)
ROSA = rampa(0x1c0410, 0x5a1034, 0xa82a62, 0xe0588e, 0xfb8fb4, 0xffc2d4, 0xfff0f2)
CREMA = rampa(0x240e0c, 0x7a4238, 0xca8a70, 0xf0c4a4, 0xfde2c8, 0xfff3e4, 0xfffcf6)
MELOCOTON = rampa(0x200806, 0x66201a, 0xb84a34, 0xee7c56, 0xffab82, 0xffd2b0, 0xfff0de)
FUCSIA = rampa(0x16020e, 0x4c0632, 0x960f60, 0xd82488, 0xf856aa, 0xff98cc, 0xffd8ea)
BLANCA = rampa(0x14141c, 0x44465c, 0x8c90a8, 0xc8cbdc, 0xeceefa, 0xffffff, 0xffffff)
AMARILLA = rampa(0x1c0c00, 0x5e2e00, 0xb86a02, 0xf2a808, 0xffd02c, 0xffe874, 0xfff8c8)
POLEN = rampa(0x1c0a00, 0x5a2c00, 0xb06a04, 0xeeaa14, 0xffd84a, 0xfff0a0)
PIPAS = rampa(0x080302, 0x1c0c06, 0x3a1c0c, 0x60341a, 0x8c5426, 0xb87a3c)
NARANJA = rampa(0x1c0600, 0x601c00, 0xb84404, 0xf47010, 0xff9c3a, 0xffc87e)
AZUL = rampa(0x040a20, 0x10255e, 0x2348a8, 0x3f76e0, 0x72a4fa, 0xb0d0ff, 0xe6f2ff)
LILA = rampa(0x0c0620, 0x2c1860, 0x5434a4, 0x825ade, 0xab8afa, 0xd2bcff, 0xf2eaff)
MORADA = rampa(0x0a0418, 0x26104c, 0x4e2490, 0x7a40cc, 0xa46cf0, 0xcca2ff, 0xeedcff)
HOJA = rampa(0x020a04, 0x08260e, 0x12501e, 0x24802e, 0x48b046, 0x86d668, 0xc8f4a0)
EUCALIPTO = rampa(0x03100c, 0x0c3226, 0x1c6048, 0x3a9070, 0x68b896, 0xa2dcbe, 0xdcf8e8)
TALLO = rampa(0x021006, 0x0a3012, 0x185a22, 0x348a34, 0x64b850, 0xa0dc7c)
PAPEL = rampa(0x16101e, 0x40345a, 0x7a6a9c, 0xaa9ccc, 0xccc2e6, 0xe2dcf6, 0xf4f0ff)
CINTA = rampa(0x1a0006, 0x5a0418, 0x9e0c2c, 0xd81c44, 0xff4c6c, 0xff94a4, 0xffd8dc)
PIEL = rampa(0x2c0e0c, 0x6a2c20, 0xb0664a, 0xe29a76, 0xf8bf9a, 0xffd6b8, 0xffe6d2)
RUBOR = rampa(0x300c0e, 0x782a2a, 0xc05450, 0xf07a72, 0xff9488, 0xffb0a4, 0xffcabe)
PELO = rampa(0x0e0403, 0x2e0f08, 0x562211, 0x803a1c, 0xac5c2c, 0xd68a4c, 0xf8c486)
VESTIDO = rampa(0x060a1c, 0x142250, 0x27428e, 0x3f68c6, 0x6c96ec, 0xa8c6ff, 0xe0ecff)
TRAJE = rampa(0x05060a, 0x0e121c, 0x1a2132, 0x2a3450, 0x424f72, 0x6476a0, 0x94a6cc)
MEJILLA = [mezcla(PIEL, RUBOR, k / 4) for k in range(5)]


# ══════════════════════════════════════════════════════════════════════
#  3 · MOTOR 3D:  mallas, proyección, luz y relleno de polígonos
# ══════════════════════════════════════════════════════════════════════
class Lienzo:
    """imagen RGB; cada celda de la terminal ocupará 2×4 de estos píxeles"""

    def __init__(self, w, h):
        self.w, self.h, self.buf = w, h, bytearray(w * h * 3)

    def pinta(self, caras):
        """algoritmo del pintor: de lejos a cerca, línea a línea"""
        w, h, buf = self.w, self.h, self.buf
        caras.sort(key=itemgetter(0))
        for _, x0, y0, x1, y1, x2, y2, x3, y3, color in caras:
            arriba = min(y0, y1, y2, y3)
            abajo = max(y0, y1, y2, y3)
            if abajo < 0 or arriba >= h:
                continue
            a = int(arriba + .5) if arriba > 0 else 0
            b = int(abajo + .5) if abajo < h else h
            if a >= b:                                   # cara de canto: una sola línea
                if a >= h:
                    continue
                izq, der = min(x0, x1, x2, x3), max(x0, x1, x2, x3)
                i = int(izq) if izq > 0 else 0
                j = int(der + 1) if der < w - 1 else w
                if j > i:
                    o = (a * w + i) * 3
                    buf[o:o + (j - i) * 3] = color * (j - i)
                continue
            for y in range(a, b):
                yc = y + .5
                izq, der = 1e9, -1e9
                if (y0 <= yc) != (y1 <= yc):
                    izq = der = x0 + (yc - y0) * (x1 - x0) / (y1 - y0)
                if (y1 <= yc) != (y2 <= yc):
                    x = x1 + (yc - y1) * (x2 - x1) / (y2 - y1)
                    if x < izq: izq = x
                    if x > der: der = x
                if (y2 <= yc) != (y3 <= yc):
                    x = x2 + (yc - y2) * (x3 - x2) / (y3 - y2)
                    if x < izq: izq = x
                    if x > der: der = x
                if (y3 <= yc) != (y0 <= yc):
                    x = x3 + (yc - y3) * (x0 - x3) / (y0 - y3)
                    if x < izq: izq = x
                    if x > der: der = x
                i = int(izq) if izq > 0 else 0
                j = int(der + 1) if der < w - 1 else w
                if j > i:
                    o = (y * w + i) * 3
                    buf[o:o + (j - i) * 3] = color * (j - i)

    def atenua(self, desde, hasta, f0, f1):
        """multiplica el brillo de las filas [desde, hasta) por un factor que va de f0 a f1"""
        paso = self.w * 3
        for y in range(max(0, int(desde)), min(self.h, int(hasta))):
            f = lerp(f0, f1, suave((y - desde) / max(1, hasta - desde)))
            if f < .995:
                lut = bytes(int(v * f) for v in range(256))
                self.buf[y * paso:(y + 1) * paso] = self.buf[y * paso:(y + 1) * paso].translate(lut)


class Malla:
    """vértices + cuadriláteros; cada cara lleva su rampa de color y cuánta luz ambiente recibe"""
    __slots__ = ("V", "Q", "N")

    def __init__(self):
        self.V, self.Q, self.N = [], [], []

    def lista(self):
        """calcula la normal de cada cara"""
        V = self.V
        self.N = N = []
        for a, b, c, d, color, ao in self.Q:
            ax, ay, az = V[a]; bx, by, bz = V[b]; cx, cy, cz = V[c]; dx, dy, dz = V[d]
            ux, uy, uz, vx, vy, vz = cx - ax, cy - ay, cz - az, dx - bx, dy - by, dz - bz
            nx, ny, nz = uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx
            n = sqrt(nx * nx + ny * ny + nz * nz) or 1.0
            N.append((a, b, c, d, color, ao, nx / n, ny / n, nz / n))
        return self

    def coloca(self, R, esc, pos, sombra=None):
        """copia girada, escalada y movida; sombra(x,y,z) oscurece lo que queda dentro del ramo"""
        (a, b, c), (d, e, f), (g, h, i) = R
        px, py, pz = pos
        m = Malla()
        m.V = V = [(px + esc * (a * x + b * y + c * z), py + esc * (d * x + e * y + f * z),
                    pz + esc * (g * x + h * y + i * z)) for x, y, z in self.V]
        m.N = [(p, q, r, s, color, ao * sombra(*V[p]) if sombra else ao, a * x + b * y + c * z,
                d * x + e * y + f * z, g * x + h * y + i * z)
               for p, q, r, s, color, ao, x, y, z in self.N]
        return m


LUZ = (-.50, .66, .56)                                   # foco: arriba, a la izquierda y delante


def proyecta(m, R, esc, pos, cam, out, ambiente=.30, luz=LUZ):
    """gira la malla, la pasa a pantalla con perspectiva y añade a out sus caras ya iluminadas"""
    (a, b, c), (d, e, f), (g, h, i) = R
    lx, ly, lz = luz
    Lx, Ly, Lz = a * lx + d * ly + g * lz, b * lx + e * ly + h * lz, c * lx + f * ly + i * lz
    vx, vy, vz = g, h, i                                 # dirección del espectador en el espacio de la malla
    a *= esc; b *= esc; c *= esc; d *= esc; e *= esc; f *= esc; g *= esc; h *= esc; i *= esc
    cx, cy, foco, dist, ox, oy = cam
    px, py, pz = pos[0] - ox, pos[1] - oy, pos[2]
    P = []
    for x, y, z in m.V:
        Z = g * x + h * y + i * z + pz
        w = foco / (dist - Z)
        P.append((cx + (a * x + b * y + c * z + px) * w, cy - (d * x + e * y + f * z + py) * w, Z))
    mete = out.append
    for A, B, C, D, color, ao, nx, ny, nz in m.N:
        v = nx * vx + ny * vy + nz * vz
        l = nx * Lx + ny * Ly + nz * Lz
        if v < 0:                                        # los pétalos se ven por las dos caras
            v, l = -v, -l
        n = int(ao * (ambiente + (.70 * l if l > 0 else -.12 * l) + .18 * (1 - v) * (1 - v)) * 63)
        x0, y0, z0 = P[A]; x1, y1, z1 = P[B]; x2, y2, z2 = P[C]; x3, y3, z3 = P[D]
        mete((z0 + z1 + z2 + z3, x0, y0, x1, y1, x2, y2, x3, y3, color[n if n < 63 else 63]))


def funde(caras, luz):
    """acerca al negro unas caras ya iluminadas"""
    tono = {}
    for i, cara in enumerate(caras):
        color = cara[9]
        if color not in tono:
            tono[color] = bytes(int(v * luz) for v in color)
        caras[i] = cara[:9] + (tono[color],)


def camara(W, H, x, y, alto, ancho=0.0):
    """encuadre: centro (x, y) y cuántas unidades de mundo caben a lo alto (y como mínimo a lo ancho)"""
    return W / 2, H / 2, 12 * (min(H / alto, W / ancho) if ancho else H / alto), 12.0, x, y


def a_pantalla(cam, p):
    w = cam[2] / (cam[3] - p[2])
    return cam[0] + (p[0] - cam[4]) * w, cam[1] - (p[1] - cam[5]) * w


# ══════════════════════════════════════════════════════════════════════
#  4 · FLORES
# ══════════════════════════════════════════════════════════════════════
def petalo(m, az, largo, ancho, r0=0.0, y0=0.0, alfa=.6, comba=-.8, copa=.25, perfil=(.55, 1.0),
           color=None, nervio=None, nv=5, nu=2, base=.35, tono=1.0, origen=(0, 0, 0)):
    """pétalo u hoja: sale con inclinación alfa, se comba a lo largo y se ahueca a lo ancho (copa)"""
    ca, sa, b = cos(az), sin(az), len(m.V)
    ox, oy, oz = origen
    r, y, paso, n = r0, y0, largo / nv, 2 * nu + 1
    for i in range(nv + 1):
        v = i / nv
        ang = alfa + comba * v
        w = ancho * max(.04, sin(pi * v ** perfil[0])) ** perfil[1] if i < nv else ancho * .05
        for j in range(n):
            u = (j - nu) / nu
            lat, h = u * w, copa * u * u * w
            rr = r - sin(ang) * h
            m.V.append((ox + rr * sa + lat * ca, oy + y + cos(ang) * h, oz + rr * ca - lat * sa))
        r += cos(ang) * paso
        y += sin(ang) * paso
    for i in range(nv):
        ao = (base + (1 - base) * min(1, (i + .5) / nv * 1.5)) * tono
        for j in range(2 * nu):
            a = b + i * n + j
            c = nervio if nervio and abs((j + .5 - nu) / nu) < .5 else color
            m.Q.append((a, a + 1, a + n + 1, a + n, c, ao))


def cupula(m, r, alto, color, n=14, k=4, y0=0.0, motas=0.0, borde=1.0):
    """media esfera moteada: el botón de margaritas y girasoles"""
    rnd, b = random.Random(3), len(m.V)
    m.V.append((0, y0 + alto, 0))
    for i in range(1, k + 1):
        a = i / k * pi / 2
        for j in range(n):
            t = j / n * TAU + (i & 1) * pi / n
            m.V.append((r * sin(a) * sin(t), y0 + alto * cos(a), r * sin(a) * cos(t)))
    for j in range(n):
        m.Q.append((b, b + 1 + j, b + 1 + (j + 1) % n, b, color, .9 * (1 - motas * rnd.random())))
    for i in range(1, k):
        a = b + 1 + (i - 1) * n
        for j in range(n):
            m.Q.append((a + j, a + n + j, a + n + (j + 1) % n, a + (j + 1) % n, color,
                        lerp(1, borde, i / k) * (1 - motas * rnd.random())))


def rosa(color, abierta=1.0, nx=5, pasos=6, vueltas=9.6, petalos=3.6, k=8.0, cierre=.62, rizo=.10,
         volante=0.0, semilla=1):
    """
    La rosa es UNA sola cinta en espiral (ecuación de Paul Nylander). El ángulo de apertura decae con
    exp(-giro): los pétalos de fuera se tumban y los del centro se cierran. abierta = 0 capullo … 1 flor.
    """
    m, rnd = Malla(), random.Random(semilla)
    ini, n = -.45, int((vueltas + .45) * petalos * pasos)
    tono = [rnd.uniform(.88, 1.08) for _ in range(80)]
    e, ap = suave(abierta * 1.25), lerp(.12, 1.0, suave(abierta))
    filas = []
    for i in range(n + 1):
        th = lerp(ini * TAU, vueltas * TAU, i / n)
        fi0 = pi / 2 * exp(-th / (k * pi))
        dentro = 1 - min(1, fi0 / 1.25)                  # 0 pétalo exterior, 1 corazón de la flor
        X = 1 - .5 * (1.25 * (1 - ((petalos * th) % TAU) / pi) ** 2 - .25) ** 2       # silueta del pétalo
        s, c, st, ct = sin(fi0 * ap), cos(fi0 * ap), sin(th), cos(th)
        filas.append((th, dentro, X))
        for j in range(nx + 1):
            x = j / nx
            y = 1.95653 * x * x * (1.27689 * x - 1) ** 2 * s
            r = X * (x * s + y * c) * (1 - cierre * dentro * x * x)
            h = X * (x * c - y * s) - rizo * (1 - dentro) * x ** 6 * 1.5
            r_cap = (.04 + .25 * sin(pi * min(1, x * .93 + .05))) * (1 - .55 * i / n)
            r, h = lerp(r_cap, r, e), lerp(X * x * 1.02, h, e)
            if volante:                                  # bordes rizados (peonía)
                o = volante * (sin(i * 2.1) * x ** 3 + .55 * sin(i * .9 + 1) * x * x)
                r, h = r * (1 + o), h + o * 1.1
            m.V.append((r * st, h, r * ct))
    f = nx + 1
    for i in range(n):
        th, dentro, X = filas[i]
        tn = tono[int(petalos * th // TAU) % 80] * (.55 + .45 * min(1, (X - .45) * 2.2))
        x0 = lerp(-.25, .52, dentro * lerp(.6, 1, abierta))   # cuanto más dentro, más lo tapan los demás
        for j in range(nx):
            ao = (.06 + .94 * limita(((j + .5) / nx - x0) / (1 - x0)) ** 1.25) * tn
            a = i * f + j
            m.Q.append((a, a + 1, a + f + 1, a + f, color, ao * 1.16 if j == nx - 1 else ao))
    return m.lista()


def peonia(color, abierta=1.0):
    return rosa(color, abierta, vueltas=8.0, petalos=4.6, k=9.5, cierre=.40, rizo=.02, volante=.055, semilla=4)


def margarita(color, centro, abierta=1.0, n=17):
    m, rnd = Malla(), random.Random(0)
    for capa, (k, alfa) in enumerate(((n, .16), (n - 4, .42))):
        for i in range(k):
            petalo(m, (i + .5 * capa) / k * TAU + rnd.uniform(-.05, .05), .80 - .08 * capa, .135, .17, .02 * capa,
                   lerp(1.35, alfa, abierta) + rnd.uniform(-.06, .06), -.45, .5, (.62, .55), color,
                   nv=4, nu=1, base=.45, tono=rnd.uniform(.86, 1.05))
    cupula(m, .27, .17, centro, 12, 3, .03, .35, .6)
    return m.lista()


def girasol(color, centro, abierta=1.0):
    m, rnd = Malla(), random.Random(0)
    for capa, (k, alfa, largo) in enumerate(((17, .05, .66), (15, .34, .60))):
        for i in range(k):
            petalo(m, (i + .5 * capa) / k * TAU + rnd.uniform(-.06, .06), largo, .150, .36, .02 * capa,
                   lerp(1.35, alfa, abierta) + rnd.uniform(-.1, .1), -.35, .6, (.70, .85), color,
                   nv=4, nu=1, base=.40, tono=rnd.uniform(.80, 1.05))
    cupula(m, .45, .14, centro, 18, 5, .02, .55)
    return m.lista()


def lirio(color, nervio, estambre, abierta=1.0):
    m = Malla()
    for i in range(6):
        c = i & 1
        petalo(m, i / 6 * TAU, 1.22 - .06 * c, .25 - .045 * c, .05, -.1, lerp(1.45, 1.02, abierta),
               lerp(-.2, -1.75, abierta), .55, (.80, .9), color, nervio, nv=8, tono=1 - .08 * c)
    for i in range(6):                                   # estambres con su antera
        s, c = sin((i + .5) / 6 * TAU), cos((i + .5) / 6 * TAU)
        b = len(m.V)
        for r, y in ((0, .05), (.12, .35), (.26, .56)):
            for d in (-.012, .012):
                m.V.append((r * s + d * c, y, r * c - d * s))
        for k in (0, 2):
            m.Q.append((b + k, b + k + 1, b + k + 3, b + k + 2, nervio, .9))
        b = len(m.V)
        for dr, dl in ((-.05, -.03), (-.05, .03), (.06, .03), (.06, -.03)):
            m.V.append(((.28 + dr) * s + dl * c, .58, (.28 + dr) * c - dl * s))
        m.Q.append((b, b + 1, b + 2, b + 3, estambre, .95))
    return m.lista()


def hortensia(colores, centro, abierta=1.0, n=46, semilla=5):
    """bola de florecillas de cuatro pétalos repartidas con el ángulo áureo"""
    m, rnd = Malla(), random.Random(semilla)
    cupula(m, .62 * lerp(.7, 1, abierta), .55 * lerp(.7, 1, abierta), colores[0], 12, 3, -.05)
    m.Q = [q[:5] + (.12,) for q in m.Q]
    for i in range(n):
        y = 1 - i / (n - 1) * 1.12
        r, t = sqrt(max(0, 1 - y * y)), i * 2.399963
        N = (r * sin(t), y, r * cos(t))
        U = (cos(t), 0, -sin(t))
        W = cruz(N, U)
        R = .74 * lerp(.6, 1, abierta) + rnd.uniform(-.04, .04)
        g, s = rnd.uniform(0, pi / 2), .215 * lerp(.4, 1, abierta)
        C = (N[0] * R, N[1] * R * .9, N[2] * R)
        color, tono = colores[rnd.randrange(len(colores))], rnd.uniform(.72, 1.05) * lerp(.55, 1, limita(y + .35))
        for k in range(4):
            a, b = g + k * pi / 2, len(m.V)
            for l, d, al in ((.10, 0, 0), (.75, -.62, .10), (1.18, 0, .16), (.75, .62, .10)):
                p, q = cos(a) * l - sin(a) * d * .75, sin(a) * l + cos(a) * d * .75
                m.V.append(tuple(C[j] + s * (U[j] * p + W[j] * q) + N[j] * al * s * 2 for j in range(3)))
            m.Q.append((b, b + 1, b + 2, b + 3, color, tono * (1.0 if k & 1 else .90)))
        b = len(m.V)
        for p, q in ((-1, -1), (1, -1), (1, 1), (-1, 1)):
            m.V.append(tuple(C[j] + .045 * (U[j] * p + W[j] * q) + N[j] * .05 for j in range(3)))
        m.Q.append((b, b + 1, b + 2, b + 3, centro, .95))
    return m.lista()


# ───────── verde y relleno ─────────
def hoja(m, p, d, largo, ancho, color, comba=-.9, copa=.45, tono=1.0, nv=5, perfil=(.62, .9)):
    petalo(m, atan2(d[0], d[2]), largo, ancho, 0, 0, atan2(d[1], hypot(d[0], d[2])), comba, copa, perfil,
           color, nv=nv, nu=1, base=.55, tono=tono, origen=p)


def tallo(m, pts, r, color, tono=1.0):
    """dos cintas cruzadas: desde cualquier lado parece redondo"""
    for ux, uz in ((r, 0), (0, r)):
        b = len(m.V)
        for x, y, z in pts:
            m.V += [(x - ux, y, z - uz), (x + ux, y, z + uz)]
        for i in range(0, 2 * len(pts) - 2, 2):
            m.Q.append((b + i, b + i + 1, b + i + 3, b + i + 2, color, tono))


def eucalipto(largo, semilla):
    m, rnd = Malla(), random.Random(semilla)
    pts = [(.25 * (i / 7) ** 2, i / 7 * largo, 0) for i in range(8)]
    tallo(m, pts, .012, TALLO, .7)
    for i in range(1, 8):
        t, e = i * 1.6 + rnd.uniform(-.3, .3), lerp(.20, .11, i / 7) * rnd.uniform(.9, 1.1)
        for k in (0, pi):
            hoja(m, pts[i], (sin(t + k), .55, cos(t + k)), e * 1.5, e * .62, EUCALIPTO, -.6, .2,
                 rnd.uniform(.8, 1.1), 3, (.8, .55))
    hoja(m, pts[-1], (.2, 1, 0), .18, .07, EUCALIPTO, -.3, .2, 1.1, 3)
    return m.lista()


def helecho(largo, semilla):
    m = Malla()
    pts = [(.35 * (i / 11) ** 2, largo * i / 11 * (1 - .12 * i / 11), 0) for i in range(12)]
    tallo(m, pts, .010, TALLO, .8)
    for i in range(1, 12):
        l = .36 * sin(pi * (i / 12) ** .75) + .05
        for s in (-1, 1):
            hoja(m, pts[i], (.25, .55, s), l, l * .17 + .012, HOJA, -.5, .3, lerp(.75, 1.1, i / 11), 3, (.7, .8))
    return m.lista()


def lavanda(largo, semilla):
    m, rnd = Malla(), random.Random(semilla)
    tallo(m, [(0, 0, 0), (.02, largo * .5, 0), (0, largo, 0)], .012, TALLO, .8)
    for i in range(44):
        v = i // 4 / 10
        t = (i % 4) * pi / 2 + (i // 4) * .8 + rnd.uniform(-.2, .2)
        r, y, e = .085 * (1 - v * .65), largo * lerp(.50, 1.08, v), .052 * (1 - .35 * v) * rnd.uniform(.8, 1.2)
        b = len(m.V)
        for dx, dy in ((-e, -e * .7), (e, -e * .7), (e * .8, e), (-e * .8, e)):
            m.V.append((sin(t) * r + cos(t) * dx, y + dy, cos(t) * r - sin(t) * dx))
        m.Q.append((b, b + 1, b + 2, b + 3, MORADA, rnd.uniform(.65, 1.1)))
    return m.lista()


def paniculata(largo, semilla):
    """la nube de florecillas blancas"""
    m, rnd = Malla(), random.Random(semilla)
    for i in range(14):
        t, a, l = rnd.uniform(0, TAU), rnd.uniform(0, .30), largo * rnd.uniform(.92, 1.08)
        x, y, z = sin(a) * sin(t) * l, cos(a) * l, sin(a) * cos(t) * l
        if i % 3 == 0:
            tallo(m, [(0, largo * .5, 0), (x * .6, y * .8, z * .6), (x, y, z)], .006, TALLO, .9)
        e = .027 * rnd.uniform(.8, 1.25)
        for k in (0, pi / 2):
            c, s, b = cos(k + t), sin(k + t), len(m.V)
            for dx, dy in ((-e, 0), (0, -e), (e, 0), (0, e)):
                m.V.append((x + c * dx, y + dy, z + s * dx))
            m.Q.append((b, b + 1, b + 2, b + 3, BLANCA, rnd.uniform(.9, 1.15)))
    return m.lista()


#           cómo se construye (según lo abierta que esté)                          tamaño  radio
ESPECIES = {
    "roja":      (lambda a: rosa(ROJA, a),                                            .45, .86),
    "granate":   (lambda a: rosa(ROJA, a, semilla=12),                                .43, .86),
    "crema":     (lambda a: rosa(CREMA, a, semilla=3),                                .41, .86),
    "rosa":      (lambda a: rosa(ROSA, a, semilla=5),                                 .41, .86),
    "fucsia":    (lambda a: rosa(FUCSIA, a, semilla=9),                               .40, .86),
    "melocoton": (lambda a: rosa(MELOCOTON, a, semilla=6),                            .41, .86),
    "peonia":    (lambda a: peonia(ROSA, a),                                          .45, .84),
    "margarita": (lambda a: margarita(BLANCA, POLEN, a),                              .37, 1.0),
    "girasol":   (lambda a: girasol(AMARILLA, PIPAS, a),                              .44, .97),
    "lirio":     (lambda a: lirio(ROSA, FUCSIA, NARANJA, a),                          .47, .90),
    "azul":      (lambda a: hortensia([AZUL, AZUL, LILA], CREMA, a),                  .42, .78),
    "lila":      (lambda a: hortensia([LILA, MORADA], CREMA, a, semilla=8),           .40, .78),
}


@lru_cache(maxsize=None)
def flor(especie, octavos=8):
    return ESPECIES[especie][0](octavos / 8)


# ══════════════════════════════════════════════════════════════════════
#  5 · EL RAMO
# ══════════════════════════════════════════════════════════════════════
CUELLO = -1.62                                           # altura a la que se atan los tallos


def en_sombra(x, y, z):
    """cuanto más adentro de la cúpula, más oscuro: es lo que separa unas flores de otras"""
    return lerp(.14, 1.0, suave((sqrt(x * x + y * y + z * z) - .70) / .44))


class Ramo:
    """32 flores en cúpula, relleno, hojas, papel y lazo; cada pieza sabe cuándo le toca salir"""
    ANILLOS = ((0, ["roja"]),
               (37, ["crema", "margarita", "melocoton", "azul", "peonia", "girasol"]),
               (68, ["peonia", "lirio", "rosa", "margarita", "granate", "lila", "girasol", "fucsia", "crema",
                     "azul", "roja", "margarita"]),
               (97, ["azul", "granate", "melocoton", "lirio", "peonia", "margarita", "rosa", "lila", "roja",
                     "margarita", "lirio", "fucsia", "lila"]))

    def __init__(self):
        rnd = random.Random(11)
        self.flores, self.verde, orden = [], [], 0
        for nivel, (polar, especies) in enumerate(self.ANILLOS):
            for i, especie in enumerate(especies):
                p = polar / 180 * pi + rnd.uniform(-.04, .04) * (nivel > 0)
                a = (i + .5 * (nivel == 2)) / len(especies) * TAU + rnd.uniform(-.05, .05)
                d = (sin(p) * sin(a), cos(p), sin(p) * cos(a))
                _, tam, r = ESPECIES[especie]
                self.flores.append((T.RAMO + .10 + .115 * orden if orden else 0, especie, d, orienta(d, rnd.uniform(0, 6)),
                                    tam * rnd.uniform(.96, 1.05), tuple(x * r for x in d)))
                orden += 1
        ocupado = [(d, .95 * tam) for _, _, d, _, tam, _ in self.flores]
        for i in range(32):                              # el relleno busca los huecos entre flores
            mejor = -9
            for _ in range(60):
                a, p = rnd.uniform(0, TAU), rnd.uniform(.25, 1.75)
                q = (sin(p) * sin(a), cos(p), sin(p) * cos(a))
                libre = min(sqrt(sum((x - y) ** 2 for x, y in zip(q, c))) - r for c, r in ocupado)
                if libre > mejor:
                    mejor, d = libre, q
            ocupado.append((d, .06))
            l = rnd.uniform(1.18, 1.34) - .20 * max(0, d[1]) ** 3     # arriba, más corto
            m = (paniculata(l + .08, i), eucalipto(l, i), lavanda(l + .05, i), helecho(l, i))[(0, 1, 2, 0, 1, 3)[i % 6]]
            self.verde.append((T.RAMO + 3.2 + .05 * i, m.coloca(orienta(d, rnd.uniform(0, 6)), 1, (0, 0, 0), en_sombra)))
        collar = Malla()
        for i in range(24):
            a, h = i / 24 * TAU + rnd.uniform(-.08, .08), rnd.uniform(-.1, .35)
            hoja(collar, (sin(a) * .95, -.18 + h * .2, cos(a) * .95), (sin(a), h + .35, cos(a)), rnd.uniform(.42, .58),
                 rnd.uniform(.11, .15), HOJA, -.9, .5, rnd.uniform(.75, 1.05))
        self.verde.append((T.RAMO + 4.2, collar.lista()))
        self._fija = {}

    def pinta(self, out, cam, pos, esc, R, t):
        lleno = t > T.RAMO + 5.6
        for n, (t0, especie, d, M, tam, sitio) in enumerate(self.flores):
            if n == 0 and t < T.RAMO + 2:                # la rosa protagonista, con malla fina
                ab = suave(tramo(t, T.FLOR + .3, T.RAMO - .5))
                g = suave(tramo(t, T.FLOR - .2, T.FLOR + .9))   # brota al llegar arriba el tallo
                if g > 0:
                    m = rosa(ROJA, ab, 8, 10)
                    pie = aplica(R, (0, sitio[1] * esc, 0))
                    proyecta(m, giro_con(R, M), esc * tam * g, tuple(p + q for p, q in zip(pos, pie)), cam, out)
                    self.sepalos(out, cam, pos, esc, R, sitio[1], tam * g, ab)
                continue
            k = tramo(t, t0 + .15, t0 + 1.35)
            if k <= 0 or (lleno and aplica(R, d)[2] < -.25):       # por detrás no se ve: no se pinta
                continue
            if k >= 1:
                if n not in self._fija:
                    self._fija[n] = flor(especie).coloca(M, tam, sitio, en_sombra)
                m = self._fija[n]
            else:
                m = flor(especie, int(suave(k * 1.1) * 8 + .5)).coloca(M, tam * rebote(k * 1.15), sitio, en_sombra)
            proyecta(m, R, esc, pos, cam, out)
        for t0, m in self.verde:
            k = tramo(t, t0, t0 + .8)
            if k > 0:
                proyecta(m, R, esc * lerp(.3, 1, rebote(k)), pos, cam, out)
        proyecta(self.tallos(t), R, esc, pos, cam, out)
        k = tramo(t, T.PAPEL, T.PAPEL + 1.7)
        if k > 0:
            proyecta(papel(int(suave(k * 1.15) * 60), int(suave(k) * 60)), R, esc, pos, cam, out, ambiente=.42)
        k = tramo(t, T.LAZO, T.LAZO + 1.3)
        if k > 0:
            proyecta(lazo(int(k * 40)), R, esc, pos, cam, out, ambiente=.40)

    def sepalos(self, out, cam, pos, esc, R, y, tam, ab):
        m = Malla()
        for i in range(5):
            petalo(m, i / 5 * TAU, .55, .11, .03, 0, lerp(1.35, -.15, ab), lerp(.1, -.6, ab), .4, (.5, .9), HOJA,
                   nv=4, nu=1, base=.6)
        proyecta(m.lista(), R, esc * tam, tuple(p + q for p, q in zip(pos, aplica(R, (0, y * esc, 0)))), cam, out)

    def tallos(self, t):
        if t > T.RAMO + 5.6 and "tallos" in self._fija:
            return self._fija["tallos"]
        m = Malla()
        for n, (t0, _, d, _, _, _) in enumerate(self.flores):
            if n == 0:
                k = suave(tramo(t, T.TALLO, T.FLOR))
                if k > 0:                                # el primer tallo sube ondulando y echa hojas
                    pts = [(.05 * sin(v * 7) * (1 - v), lerp(CUELLO - .5, .90, v), .04 * sin(v * 5) * (1 - v))
                           for v in (i / 14 * k for i in range(15))]
                    tallo(m, pts, .030, TALLO, .85)
                    quita = 1 - suave(tramo(t, T.RAMO + .5, T.RAMO + 3))
                    for i, v in enumerate((.36, .50, .63, .76)):
                        g = rebote(tramo(k, v, v + .22)) * quita
                        if k > v and g > .02:
                            a = i * 2.6 + .9
                            hoja(m, (.05 * sin(v * 7) * (1 - v), lerp(CUELLO - .5, .90, v), 0), (sin(a), .75, cos(a) * .6),
                                 .62 * g, .15 * g, HOJA, -1.0, .5)
                continue
            k = suave(tramo(t, t0 - .45, t0 + .25))
            if k > 0:
                tallo(m, [(d[0] * .88 * v ** 1.5, lerp(CUELLO, d[1] * .88, v), d[2] * .88 * v ** 1.5)
                          for v in (i / 5 * k for i in range(6))], .022, TALLO, .55)
        k = suave(tramo(t, T.RAMO + .3, T.RAMO + 2.5))
        for i in range(16):                              # manojo por debajo de la atadura
            a, r = i * 2.4, .05 + .10 * (i * 7 % 16) / 16
            if k > 0:
                tallo(m, [(sin(a) * r, CUELLO + .05, cos(a) * r),
                          (sin(a) * r * 1.9, CUELLO + .05 - (.57 + .05 * (i % 4)) * k, cos(a) * r * 1.9)],
                      .026, TALLO, .75 + .15 * (i % 3))
        m.lista()
        if t > T.RAMO + 5.6:
            self._fija["tallos"] = m
        return m


def giro_con(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def radio_papel(y):
    """radio del cucurucho, por delante, a la altura y"""
    v = max(0.0, (y - CUELLO + .10) / (-.36 - CUELLO + .10))
    return .15 + .05 * (1 - v) + 1.24 * v ** 1.25 + .10 * v ** 6


@lru_cache(maxsize=4)
def papel(sube, gira, nu=54, nv=9):
    """cucurucho: alto por detrás, abierto por delante y con el borde ondulado (sube y gira: 0…60)"""
    m, luz = Malla(), []
    for i in range(nu + 1):
        a = pi + i / nu * TAU * gira / 60 + .35
        luz.append(lerp(.66, 1.0, suave(.75 + cos(a))))  # por dentro, el fondo queda en sombra
        alto = lerp(.62, -.36, (.5 + .5 * cos(a)) ** .8) + .10 * cos(a * 5) + .06 * sin(a * 9 + 1)
        for j in range(nv + 1):
            v = j / nv * sube / 60
            r = .15 + .05 * (1 - v) + 1.24 * v ** 1.25 + .05 * sin(a * 13) * v * v + .10 * v ** 6
            m.V.append((sin(a) * r, lerp(CUELLO - .10, alto, v), cos(a) * r))
    for i in range(nu):
        for j in range(nv):
            q = i * (nv + 1) + j
            m.Q.append((q, q + 1, q + nv + 2, q + nv + 1, PAPEL,
                        (.62 + .38 * (j + .5) / nv) * (1.0 if i % 3 else .90) * luz[i]))
    return m.lista()


@lru_cache(maxsize=4)
def lazo(k40):
    """banda, dos asas, dos colas y nudo (k40: 0…40)"""
    m, k, y0, n = Malla(), k40 / 40, CUELLO + .16, 20
    for i in range(n + 1):
        a = i / n * TAU
        m.V += [(sin(a) * .235, y0 - .085, cos(a) * .235), (sin(a) * .275, y0 + .085, cos(a) * .275)]
    m.Q = [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2, CINTA, .85) for i in range(int(n * min(1, k * 2.5)))]
    e, cola = rebote(tramo(k, .4, .85)), suave(tramo(k, .5, 1))

    def tira(pts, anchos, luces):
        b = len(m.V)
        for (x, y, z), (wx, wy) in zip(pts, anchos):
            m.V += [(x - wx, y - wy, z), (x + wx, y + wy, z)]
        m.Q += [(b + 2 * i, b + 2 * i + 1, b + 2 * i + 3, b + 2 * i + 2, CINTA, l) for i, l in enumerate(luces)]

    if k > .4:
        for s in (-1, 1):
            asa = [i / 12 * TAU for i in range(13)]
            tira([(s * (.05 + .2232 * (1 - cos(t))) * e, y0 + (.20 * sin(t) * (.55 + .225 * (1 - cos(t))) + .07 * (1 - cos(t))) * e,
                   .30 + .10 * sin(t / 2) * e + (.10 if t < 3.3 else .02)) for t in asa],
                 [(.018 * s * e, .105 * e * (.55 + .45 * sin(t / 2))) for t in asa],
                 [1.05 if i < 6 else .62 for i in range(12)])
            col = [i / 8 * cola for i in range(9)]
            tira([(s * (.03 + .26 * v + .05 * sin(v * 7)), y0 - .05 - .86 * v, .31 + .09 * sin(v * 6 + s)) for v in col],
                 [(.070 * (.7 + .4 * v), .02 * s) for v in col], [.98 - .25 * (i % 3 == 1) for i in range(8)])
        b = len(m.V)
        m.V += [(x * e, y0 + y * e, .45) for x, y in ((-.075, -.085), (.075, -.085), (.085, .085), (-.085, .085))]
        m.Q.append((b, b + 1, b + 2, b + 3, CINTA, 1.15))
    return m.lista()


# ══════════════════════════════════════════════════════════════════════
#  6 · LA CHICA Y LAS MANOS
# ══════════════════════════════════════════════════════════════════════
#          altura  ancho delante detrás centro
CABEZA = ((-.520, .045, .060, .05, .235), (-.495, .112, .135, .10, .185), (-.45, .176, .205, .16, .138),
          (-.38, .236, .268, .24, .092), (-.28, .290, .320, .31, .055), (-.16, .330, .350, .37, .025),
          (-.02, .350, .362, .41, .0), (.12, .352, .365, .43, -.01), (.26, .328, .340, .40, -.015),
          (.38, .265, .270, .32, -.02), (.46, .170, .170, .21, -.025), (.505, .06, .06, .07, -.03))
TORSO = ((-2.60, .56, .32, -.02), (-2.25, .47, .27, -.02), (-1.98, .41, .235, -.02), (-1.72, .45, .26, .0),
         (-1.45, .515, .315, .03), (-1.25, .565, .285, .015), (-1.08, .625, .235, -.02), (-.97, .60, .205, -.04),
         (-.89, .47, .185, -.05), (-.82, .31, .165, -.055), (-.76, .20, .15, -.05), (-.70, .150, .140, -.035),
         (-.60, .132, .130, -.02), (-.40, .135, .135, -.02))
CABEZON = 1.18                                           # proporción de dibujo animado


def nariz(x, y):
    return .030 * exp(-((x / .040) ** 2 + ((y + .19) / .060) ** 2))


@lru_cache(maxsize=8)
def cabeza(rubor, nt=36, ny=30):
    """rubor: 0…4"""
    m = Malla()
    ys = [lerp(-.520, .505, i / ny) for i in range(ny + 1)]
    for y in ys:
        w, f, b, c = tabla(CABEZA, y)
        for j in range(nt):
            s, k = sin(j / nt * TAU), cos(j / nt * TAU)
            m.V.append((w * s, y, c + (f if k > 0 else b) * k + (nariz(w * s, y) if k > .2 else 0)))
    for i in range(ny):
        for j in range(nt):
            a, b = i * nt + j, i * nt + (j + 1) % nt
            x, y, color = (m.V[a][0] + m.V[b][0]) / 2, (ys[i] + ys[i + 1]) / 2, PIEL
            if m.V[a][2] > 0:                            # mejillas
                d = hypot((abs(x) - .200) / .120, (y + .172) / .075)
                color = MEJILLA[int(limita((1.25 - d) * 1.15) * rubor + .5)]
            m.Q.append((a, b, b + nt, a + nt, color, 1.0))
    return m.lista()


@lru_cache(maxsize=1)
def torso(nt=28, ny=30):
    m, base = Malla(), 22                                # la fila «base» es el borde del escote
    for i in range(ny + 1):
        y0 = lerp(-2.6, -.40, i / ny)
        for j in range(nt):
            s, c = sin(j / nt * TAU), cos(j / nt * TAU)
            x = tabla(TORSO, y0)[0] * s                  # las filas se curvan para seguir el escote
            y = y0 + exp(-((i - base) / 3) ** 2) * lerp(.13, .50 * x * x, suave(c * 1.5 + .5))
            a, b, z = tabla(TORSO, y)
            m.V.append((a * s, y, z + b * c))
    for i in range(ny):
        for j in range(nt):
            q, r = i * nt + j, i * nt + (j + 1) % nt
            if i >= base:
                color, ao = PIEL, .98 if i < base + 3 else lerp(.80, .50, (i - base - 3) / 5)
            else:
                color, ao = VESTIDO, 1.14 if i == base - 1 else (.97, .97, .88)[j % 3]
            m.Q.append((q, r, r + nt, q + nt, color, ao))
    return m.lista()


def mechon(m, pts, anchos, tono, sube=0.0):
    """cinta abombada que sigue la curva del pelo con la cara buena siempre hacia fuera"""
    b, n = len(m.V), len(pts)
    for i, (x, y, z) in enumerate(pts):
        p, q = pts[max(0, i - 1)], pts[min(n - 1, i + 1)]
        T_ = unidad(q[0] - p[0], q[1] - p[1], q[2] - p[2])
        O = unidad(x, max(0, y - .02), z + .035)
        d = O[0] * T_[0] + O[1] * T_[1] + O[2] * T_[2]
        O = unidad(O[0] - d * T_[0], O[1] - d * T_[1], O[2] - d * T_[2])
        S, w = cruz(T_, O), anchos[i]
        for u in (-1, -.5, 0, .5, 1):
            h = sube - .28 * u * u * w
            m.V.append((x + S[0] * u * w + O[0] * h, y + S[1] * u * w + O[1] * h, z + S[2] * u * w + O[2] * h))
    for i in range(n - 1):
        for j in range(4):
            a = b + i * 5 + j
            m.Q.append((a, a + 1, a + 6, a + 5, PELO, tono * (1.0 if j in (1, 2) else .82)))


def melena(fase=0.0, viento=0.0):
    """raya al lado, flequillo que barre la frente y melena larga; fase la hace ondear"""
    m, rnd, px = Malla(), random.Random(4), .080

    def cae(ctrl, ancho, n=15, tono=1.0, punta=.10, onda=.03, sube=0.0):
        f, pts, an = rnd.uniform(0, TAU), [], []
        for i, (x, y, z) in enumerate(curva(ctrl, n)):
            t, q = i / (n - 1), max(0.0, -.10 - y)       # solo se mueve por debajo de la oreja
            w = onda * min(1, q * 2.2)
            pts.append((x + sin(y * 7 + f + fase) * w + viento * q * q * .35, y, z + cos(y * 5.6 + f + fase) * w * .6))
            an.append(ancho * lerp(.62, 1, suave(t * 3)) * (1 if t < .6 else lerp(1, punta, ((t - .6) / .4) ** 1.6)))
        mechon(m, pts, an, tono * rnd.uniform(.84, 1.10), sube)

    for k in range(15):                                  # por detrás
        u = k / 7 - 1
        bx, bz, L = sin(u * 1.75), -cos(u * 1.75), rnd.uniform(1.12, 1.34)
        cae([(px * (1 - abs(u)) + .10 * u, .555, -.20 + .10 * abs(u)), (.30 * bx, .44, -.03 + .33 * bz),
             (.43 * bx, .12, -.03 + .47 * bz), (.455 * bx, -.25, -.03 + .46 * bz), (.50 * bx, -.62, -.05 + .40 * bz),
             (.50 * bx, -L, -.03 + .40 * bz)], .115, 15, .80, .25, .045)
    for s in (-1, 1):                                    # por delante de los hombros
        for k in range(8):
            v, L = k / 7, rnd.uniform(1.02, 1.26) + .06 * k / 7
            zf, xo = lerp(.23, -.02, v), lerp(.375, .455, v)
            cae([(px + s * .02, .562, lerp(.16, -.06, v)), (px * .5 + s * lerp(.235, .27, v), .475, lerp(.20, .02, v)),
                 (s * xo, .18, zf * .86), (s * (xo + .03), -.12, zf * .80), (s * (xo + .045), -.45, zf * .95 + .05),
                 (s * (xo + .035 - .02 * v), -.80, .25 - .05 * v), (s * (xo - .02), -L, .24)],
                lerp(.056, .066, v), 17, 1.0, .14, .045, .007 * (7 - k))
    for k in range(7):                                   # flequillo, lado largo
        v = k / 6
        cae([(px - .005, .560, .17), (px - .05 - .06 * v, lerp(.435, .500, v), lerp(.360, .27, v)),
             (lerp(-.085, -.175, v), lerp(.245, .405, v), lerp(.418, .33, v)),
             (lerp(-.215, -.300, v), lerp(.090, .270, v), lerp(.385, .255, v)),
             (lerp(-.318, -.375, v), lerp(-.075, .080, v), lerp(.285, .195, v)),
             (lerp(-.372, -.405, v), lerp(-.250, -.12, v), lerp(.220, .165, v))], .058, 13, 1.10, .14, 0, .013 * (6 - k))
    for k in range(5):                                   # flequillo, lado corto
        v = k / 4
        cae([(px + .010, .560, .17), (px + .065 + .04 * v, lerp(.425, .495, v), lerp(.350, .27, v)),
             (lerp(.215, .275, v), lerp(.270, .390, v), lerp(.372, .27, v)),
             (lerp(.312, .350, v), lerp(.110, .230, v), lerp(.290, .205, v)),
             (lerp(.368, .395, v), lerp(-.04, .05, v), lerp(.225, .170, v)),
             (lerp(.385, .410, v), lerp(-.23, -.15, v), lerp(.205, .150, v))], .054, 13, 1.08, .14, 0, .013 * (4 - k))
    return m.lista()


@lru_cache(maxsize=1)
def casquete(nt=30, ny=16):
    """cuero cabelludo oscuro, para que no haya huecos entre mechones"""
    m = Malla()
    for i in range(ny + 1):
        p = lerp(.02, 1.95, i / ny)
        m.V += [(.392 * sin(p) * sin(j / nt * TAU), .055 + .49 * cos(p), -.035 + .432 * sin(p) * cos(j / nt * TAU))
                for j in range(nt)]
    for i in range(ny):
        for j in range(nt):
            if lerp(.02, 1.95, (i + .5) / ny) <= .62 + 1.6 * (1 - max(0, cos((j + .5) / nt * TAU))) ** 1.2:
                q, r = i * nt + j, i * nt + (j + 1) % nt
                m.Q.append((q, r, r + nt, q + nt, PELO, .42))
    return m.lista()


def rasgos(abre=1.0, mira=(0.0, 0.0), feliz=0.0, ceja=0.0, boca=0.0, sonrisa=.5, brillo=1.0):
    """
    Ojos, cejas, nariz y boca como tiras verticales [(x, arriba, abajo)] sobre la piel.
    abre 0…1 párpados · feliz 0…1 ojos de «^ ^» · ceja −1…1 · boca 0…1 abierta · sonrisa 0…1
    """
    T_, n, op = [], 12, abre * (1 - feliz)
    for s in (-1, 1):
        cx, cy, W = s * .166, -.062, .102
        xs, sup, inf = [], [], []
        for i in range(n + 1):
            u = i / n * 2 - 1
            cerrado = -.044 * (1 - u * u) + .008
            y1 = lerp(cerrado, .084 * (1 - abs(u) ** 2.4) + .010 * u * s, abre)
            y2 = lerp(cerrado, -.070 * (1 - abs(u) ** 2.6) + .008 * u * s, abre)
            arco = .056 * (1 - u * u) - .026
            xs.append(cx + W * u); sup.append(cy + lerp(y1, arco, feliz)); inf.append(cy + lerp(y2, arco, feliz))
        if op > .12:
            T_.append((s, 0xfdf6f2, list(zip(xs, sup, inf))))
            ix, iy = cx + mira[0] * .030, cy + .004 + mira[1] * .022
            for rx, ry, dy, color in ((.067, .080, 0, 0x1c3a22), (.056, .067, -.005, 0x3f7d42),
                                      (.045, .036, -.030, 0x8fd07a), (.028, .036, .004, 0x0a0c0a)):
                tira = []
                for i in range(9):                       # el iris se recorta con los párpados
                    x, h = ix + rx * (i / 4 - 1), ry * sqrt(max(0, 1 - (i / 4 - 1) ** 2))
                    j = ((x - cx) / W + 1) / 2 * n
                    if 0 <= j <= n:
                        q = min(n - 1, int(j))
                        a = min(iy + dy + h, lerp(sup[q], sup[q + 1], j - q))
                        b = max(iy + dy - h, lerp(inf[q], inf[q + 1], j - q))
                        if a >= b:
                            tira.append((x, a, b))
                T_.append((s, color, tira))
            for dx, dy, r in ((-.022, .034, .022 * brillo), (.022, -.028, .012 * brillo)):
                a, b = min(iy + dy + r, cy + .074 * op), iy + dy - r
                if a > b:
                    T_.append((s, 0xffffff, [(ix + dx - r, a, b), (ix + dx + r, a, b)]))
        T_.append((s, 0x1a0806, [(x + (.012 * s if i == (n if s > 0 else 0) else 0),
                                  a + .029 * (.35 + .65 * min(1, 1.25 - abs(i / 6 - 1))) + (.012 if (i / 6 - 1) * s > .75 else 0),
                                  a - .004) for i, (x, a) in enumerate(zip(xs, sup))]))
        if op > .3:
            T_.append((s, 0x8a4a3c, [(x, b + .002, b - .007) for x, b in list(zip(xs, inf))[2:-2]]))
            T_.append((s, 0xc98468, [(x, a + .040, a + .033) for x, a in list(zip(xs, sup))[2:-1]]))
        T_.append((s * 4, 0x4a1e10, [(cx + s * (.184 * v - .088),
                                  .076 + .032 * sin(pi * v ** .8) + ceja * (.034 + .014 * (1 - v)),
                                  .076 + .032 * sin(pi * v ** .8) + ceja * (.034 + .014 * (1 - v)) - .025 * (1 - .5 * v))
                                 for v in (i / 8 for i in range(9))]))
    T_.append((2, 0xd98a6c, [(-.020, -.214, -.222), (0, -.217, -.227), (.020, -.214, -.222)]))
    T_.append((2, 0xfff0e2, [(-.012, -.170, -.196), (.006, -.166, -.198)]))
    w, c = lerp(.066, .108, sonrisa) * (1 - .25 * boca * (1 - sonrisa)), []
    for i in range(9):
        u = i / 4 - 1
        c.append((w * u, -.326 + sonrisa * .030 * u * u, 1 - u * u))
    if boca > .06:
        ab, h = .105 * boca, .010 * boca
        T_.append((3, 0x5c1016, [(x, y + .004 + h * k, y - ab * k ** .6) for x, y, k in c]))
        T_.append((3, 0xfff6f2, [(x * .86, y + .004 + h * k, y - .026 * boca * k ** .5) for x, y, k in c]))
        if boca > .3:
            T_.append((3, 0xe06a70, [(x * .62, y - ab * .62 * k ** .6 - .004, y - ab * .95 * k ** .6) for x, y, k in c]))
        T_.append((3, 0xd4505c, [(x * 1.04, y + .018 * k + .006, y + .003 + h * k) for x, y, k in c]))
        T_.append((3, 0xe46a72, [(x * .9, y - ab * k ** .6 + .004, y - ab * k ** .6 - .018 * k) for x, y, k in c]))
    else:
        T_.append((3, 0xd8606a, [(x * .92, y + .018 * k, y) for x, y, k in c]))
        T_.append((3, 0xec8086, [(x * .78, y - .002, y - .030 * k) for x, y, k in c]))
        T_.append((3, 0x7a2028, [(x * 1.08, y + .006, y - .007) for x, y, k in c]))
    return T_


def pinta_rasgos(tiras, R, esc, pos, cam, out):
    def punto(x, y):
        w, f, _, c = tabla(CABEZA, y)
        z = c + f * sqrt(max(0, 1 - (x / w) ** 2)) + nariz(x, y) + .004
        p = aplica(R, (x * esc, y * esc, z * esc))
        p = (p[0] + pos[0], p[1] + pos[1], p[2] + pos[2])
        return a_pantalla(cam, p) + (p[2],)

    capa = {-1: (-.166, -.062), 1: (.166, -.062), -4: (-.166, .09), 4: (.166, .09), 2: (0, -.20), 3: (0, -.32)}
    capa = {g: 4 * punto(*p)[2] + .15 for g, p in capa.items()}      # cada rasgo, a una sola profundidad
    for k, (g, color, tira) in enumerate(tiras):
        color = rgb(color)
        P = [punto(x, a)[:2] + punto(x, b)[:2] for x, a, b in tira]
        for p, q in zip(P, P[1:]):
            out.append((capa[g] + k * 1e-3, p[0], p[1], q[0], q[1], q[2], q[3], p[2], p[3], color))


# ───────── brazos y manos ─────────
def tubo(m, pts, radios, eje, color, n=10, tono=1.0, tapa=True):
    """tubo de sección elíptica: radios = [(a lo largo de eje, en la otra dirección)]"""
    b, k = len(m.V), len(pts)
    for i, (x, y, z) in enumerate(pts):
        p, q = pts[max(0, i - 1)], pts[min(k - 1, i + 1)]
        T_ = unidad(q[0] - p[0], q[1] - p[1], q[2] - p[2])
        d = eje[0] * T_[0] + eje[1] * T_[1] + eje[2] * T_[2]
        E = unidad(eje[0] - d * T_[0], eje[1] - d * T_[1], eje[2] - d * T_[2])
        F, (ra, rb) = cruz(T_, E), radios[i]
        for j in range(n):
            c, s = cos(j / n * TAU) * ra, sin(j / n * TAU) * rb
            m.V.append((x + E[0] * c + F[0] * s, y + E[1] * c + F[1] * s, z + E[2] * c + F[2] * s))
    for i in range(k - 1):
        for j in range(n):
            q, r = b + i * n + j, b + i * n + (j + 1) % n
            m.Q.append((q, r, r + n, q + n, color, tono))
    if tapa:
        q = b + (k - 1) * n
        for j in range(n // 2 - 1):
            m.Q.append((q + j, q + j + 1, q + n - 2 - j, q + n - 1 - j, color, tono))


def codo(S, W, l1, l2, hacia):
    """cinemática inversa de dos huesos: dado hombro y muñeca, dónde cae el codo"""
    v = (W[0] - S[0], W[1] - S[1], W[2] - S[2])
    n = sqrt(v[0] ** 2 + v[1] ** 2 + v[2] ** 2)
    u, d = unidad(*v), min(n, (l1 + l2) * .999)
    a = (l1 * l1 - l2 * l2 + d * d) / (2 * d)
    h = sqrt(max(0, l1 * l1 - a * a))
    k = sum(p * q for p, q in zip(hacia, u))
    P = unidad(*(p - k * q for p, q in zip(hacia, u)))
    return tuple(S[i] + u[i] * a + P[i] * h for i in range(3))


def mano(m, c, M, lado, radio, a0, a1, palma, muneca, pulgar, esc=1.0, abre=0.0):
    """
    Mano que rodea un eje: cuatro dedos en arco de a0° a a1°, palma y pulgar.
    lado = −1/+1 la refleja · abre 0…1 la va soltando. Devuelve dónde queda la muñeca.
    """
    def w(x, y, z):
        p = aplica(M, (x * -lado, y, z))
        return c[0] + p[0], c[1] + p[1], c[2] + p[2]

    eje, rf, g = (M[0][1], M[1][1], M[2][1]), .0255 * esc, pi / 180
    R = radio + rf * .9
    for i, largo in enumerate((1.0, 1.06, 1.0, .84)):
        y, fin, Rk = (1.5 - i) * .053 * esc, lerp(a0, a1, largo * (1 - .55 * abre)), R * (1 + .55 * abre)
        pts, rr = [], []
        for k in range(8):
            t = k / 7
            a = lerp(a0, fin, t) * g
            pts.append(w(cos(a) * Rk, y * (1 + .18 * abre * t) - .0072 * esc * t * (i - 1.5), sin(a) * Rk))
            rr.append((rf * lerp(1.08, .80, t * t), rf * lerp(1.0, .80, t * t)))
        tubo(m, pts, rr, eje, PIEL, 7, (1.0, 1.03, 1.0, .96)[i])
    pts, rr = [], []
    for k in range(7):
        t = k / 6
        a, s = lerp(a0, palma, t) * g, suave((t - .35) / .65)
        pts.append(w(lerp(cos(a) * R, muneca[0], s), muneca[1] * s, lerp(sin(a) * R, muneca[2], s)))
        rr.append((lerp(.108, .062, t ** 1.3) * esc, lerp(.030, .052, t) * esc))
    tubo(m, pts[::-1], rr[::-1], eje, PIEL, 10, .97)
    pts, rr = [], []
    for k in range(7):
        t = k / 6
        a, q = lerp(pulgar[0], lerp(pulgar[0], pulgar[1], 1 - .5 * abre), t) * g, R * (1 + .10 * sin(t * pi) + .45 * abre * t) + .006
        pts.append(w(cos(a) * q, lerp(.02, pulgar[2], suave(t * 1.4)) * esc, sin(a) * q))
        rr.append((rf * lerp(1.45, .95, t), rf * lerp(1.3, .92, t)))
    tubo(m, pts, rr, eje, PIEL, 7, 1.02)
    return w(*muneca)


def manga(m, S, E, W, n=15):
    """del hombro a la muñeca pasando por el codo, con el doblez redondeado y un puño al final"""
    pts, rr, r = [], [], (.150, .120, .098, .080)
    for i in range(n):
        t = i / (n - 1)
        pts.append(lerp3(lerp3(S, E, min(1, t * 2)), lerp3(E, W, max(0, t * 2 - 1)), suave((t - .28) / .44)))
        q = min(2, int(t * 3))
        k = lerp(r[q], r[q + 1], t * 3 - q) * (1 + .05 * sin(i * 2.3)) * sqrt(min(1, (t + .012) / .13))
        rr.append((k, k))
    tubo(m, pts, rr, (.2, .3, 1), VESTIDO, 12, .95, False)
    d = unidad(*(b - a for a, b in zip(pts[-2], pts[-1])))
    tubo(m, [tuple(p + q * s for p, q in zip(pts[-1], d)) for s in (-.02, .055)], [(.086, .086)] * 2, (.2, .3, 1),
         VESTIDO, 12, 1.12, False)


#            radio  a0   a1  palma  muñeca (x, y, z)      pulgar (a0, a1, y)
REPOSO = (.050, 205, 60, 235, .00, .17, -.03, 200, 110, .06)
JUNTAS = (.045, 205, 70, 240, -.07, -.18, -.05, 200, 100, .10)


class Chica:
    HOMBRO = (.545, -1.06, -.03)

    def __init__(self):
        self.broche = margarita(BLANCA, POLEN, n=11)     # la margarita del pelo

    def cara(self, t):
        """la actuación: qué hace la cara en cada momento"""
        abre = clave(t, (T.OJOS, 0), (T.OJOS + .22, 1.12), (T.OFRECE + .8, 1.0))
        for tb in (T.OJOS + 1.7, T.COGE + .6, T.ABRAZA + 1.5, T.MIRA + 2.0, T.BUCLE + 1.6):
            abre *= limita(abs(t - tb) / .10)            # parpadeos
        return dict(
            abre=abre,
            mira=(clave(t, (T.OJOS, 0), (T.OJOS + .3, -.55), (T.COGE, -.75), (T.ABRAZA + 1, -.25), (T.HUELE, 0)),
                  clave(t, (T.OJOS, 0), (T.OFRECE, -.3), (T.COGE, -.7), (T.HUELE, -1), (T.MIRA, .1))),
            feliz=suave(tramo(t, T.HUELE + .6, T.HUELE + 1.0)) - suave(tramo(t, T.MIRA, T.MIRA + .3))
            + suave(tramo(t, T.BUCLE + 3.0, T.BUCLE + 3.3)) - suave(tramo(t, T.BUCLE + 5.3, T.BUCLE + 5.6)),
            ceja=clave(t, (T.OJOS, .1), (T.OJOS + .3, 1.0), (T.COGE, .55), (T.HUELE, .3), (T.HUELE + 1, .6), (T.MIRA, .3)),
            boca=clave(t, (T.OJOS, 0), (T.OJOS + .3, .80), (T.OFRECE, .55), (T.COGE, .50), (T.HUELE, .40), (T.HUELE + .6, 0),
                       (T.MIRA, 0), (T.MIRA + .6, .42), (T.TEXTO + 1, .30)),
            sonrisa=clave(t, (T.OJOS - 1.5, .6), (T.OJOS, .75), (T.OJOS + .25, .10), (T.OFRECE, .95), (T.HUELE, 1.0)),
            brillo=clave(t, (T.OJOS, 1), (T.OJOS + .5, 1.45), (T.COGE, 1.1), (T.MIRA, 1.1), (T.MIRA + .5, 1.35)))

    def pinta(self, out, cam, t, ramo_en):
        aire = .010 * sin(TAU * t / 3)                   # respira
        o = (0, aire, clave(t, (T.OFRECE, 0), (T.COGE + .6, .10), (T.ABRAZA + 1, 0)))
        yaw = clave(t, (T.OJOS, -.10), (T.OJOS + .6, -.44), (T.COGE + .8, -.38), (T.ABRAZA + 1.4, -.10), (T.HUELE + 1, .06),
                    (T.MIRA, .06), (T.MIRA + 1, -.04)) + .02 * sin(TAU * t / 6 + 1)
        pitch = clave(t, (T.OJOS, .02), (T.OJOS + .4, -.02), (T.COGE, .15), (T.HUELE, .18), (T.HUELE + 1.1, .30),
                      (T.MIRA - .2, .30), (T.MIRA + .7, .02)) + .5 * aire
        roll = clave(t, (T.OJOS, .05), (T.OJOS + .5, -.05), (T.ABRAZA, -.02), (T.HUELE + 1, .10), (T.MIRA + 1, .11)) + .012 * sin(TAU * t / 6)
        R0, R = giro(clave(t, (T.OJOS, -.06), (T.COGE, -.24), (T.ABRAZA + 1.4, 0))), giro(yaw, pitch, roll)
        cuello = (0, -.42, -.05)                         # la cabeza pivota sobre el cuello
        pos = tuple(a + b + d for a, b, d in zip(aplica(R, tuple(-p * CABEZON for p in cuello)), cuello, o))
        rubor = clave(t, (T.OJOS, 1.2), (T.OFRECE, 3), (T.HUELE, 4))
        proyecta(torso(), R0, 1, o, cam, out, .40)
        proyecta(cabeza(int(rubor + .5)), R, CABEZON, pos, cam, out, .50, (-.35, .45, .82))
        proyecta(casquete(), R, CABEZON, pos, cam, out, .40)
        proyecta(melena(TAU * t / 3, .10 * sin(TAU * t / 6)), R, CABEZON, pos, cam, out, .40)
        flor_ = aplica(R, (.415 * CABEZON, .20 * CABEZON, .20 * CABEZON))
        proyecta(self.broche, giro_con(R, orienta((.75, .25, .62))), .155, tuple(p + q for p, q in zip(pos, flor_)),
                 cam, out, .45)
        pinta_rasgos(rasgos(**self.cara(t)), R, CABEZON, pos, cam, out)
        proyecta(self.brazos(t, o, aire, R0, ramo_en), IDENTIDAD, 1, (0, 0, 0), cam, out, .44)

    def brazos(self, t, o, aire, R0, ramo_en):
        """en reposo → manos juntas de la emoción → sujetando el ramo"""
        juntas = suave(tramo(t, T.OJOS + .7, T.OFRECE + .3))
        ramo_pos, pitch, roll = ramo_en
        m = Malla()
        for s, h, espera in ((-1, -1.16, 0), (1, -1.30, .12)):
            coge = suave(tramo(t, T.COGE - .9 + espera, T.COGE + .1 + espera))
            r = radio_papel(h) * TALLA + .012
            agarre = (r, 205, 108, 235, -r - .13, -.05, -.13, 200, 120, .125)
            quieta = lerp3((s * .66 + o[0], -2.10 + aire, .10), (s * .105, -1.02 + aire, .47 + .03 * s), juntas)
            sitio = aplica(giro(0, pitch, roll), (0, h * TALLA, 0))
            c = lerp3(quieta, tuple(a + b for a, b in zip(ramo_pos, sitio)), coge)
            g = lerp3(lerp3(REPOSO, JUNTAS, juntas), agarre, coge)
            M = giro(0, lerp(-.2 * juntas, pitch, coge), lerp(.55 * s * juntas, roll, coge))
            W = mano(m, c, M, s, *g[:4], g[4:7], g[7:], 1.02, .35 * sin(pi * coge))
            S = tuple(a + b for a, b in zip(aplica(R0, (s * self.HOMBRO[0],) + self.HOMBRO[1:]), o))
            largo = max(1.0, sqrt(sum((a - b) ** 2 for a, b in zip(W, S))) / lerp(1.27, 1.17, coge))
            manga(m, S, codo(S, W, .66 * largo, .62 * largo, lerp3((s * .30, -1, -.40), (s * .65, -.80, .25), coge)), W)
        return m.lista()


def mano_que_regala(out, cam, ramo_en, abre, lejos):
    """brazo de traje que entra por la izquierda y sujeta los tallos"""
    pos, pitch, roll = ramo_en
    M = giro(0, pitch, roll)
    m, p = Malla(), aplica(M, (0, -1.83 * TALLA, 0))
    c = (pos[0] + p[0] - lejos, pos[1] + p[1] - .10 * lejos, pos[2] + p[2])
    W = mano(m, c, M, -1, .17 * TALLA + .012, -38, 158, 212, (-.40, -.045, -.10), (205, 62, .150), 1.45, abre)
    codo_ = (W[0] - 1.9, W[1] - .50, W[2] - .15)
    pts = [(x, y + .03 * sin(k * 1.3), z) for k, (x, y, z) in enumerate(lerp3(codo_, W, i / 7) for i in range(8))]
    tubo(m, pts[:-1] + [lerp3(pts[-2], pts[-1], .80)], [(.175 - .008 * k + .006 * (k % 2), .165 - .008 * k) for k in range(8)],
         (0, 1, .2), TRAJE, 14, .95, False)
    tubo(m, [lerp3(pts[-2], pts[-1], q) for q in (.76, .92)], [(.112, .108), (.110, .106)], (0, 1, .2), BLANCA, 14, 1.0, False)
    proyecta(m.lista(), IDENTIDAD, 1, (0, 0, 0), cam, out, .44)


# ══════════════════════════════════════════════════════════════════════
#  7 · EFECTOS:  pétalos al viento, corazones, polvo de luz y letra a mano
# ══════════════════════════════════════════════════════════════════════
@lru_cache(maxsize=None)
def petalo_suelto(k):
    m = Malla()
    petalo(m, 0, 1.0, .42, 0, 0, .5, -1.0, .6, (.75, .6), (ROJA, ROSA, CREMA, FUCSIA)[k], nv=3, nu=1, base=.7)
    return m.lista()


@lru_cache(maxsize=None)
def corazon(k):
    """corazón hinchado: la curva clásica de senos y cosenos, con volumen"""
    m, n, color = Malla(), 20, (ROJA, ROSA, FUCSIA)[k]
    for cara in (1, -1):
        b = len(m.V)
        for r in (1.0, .72, .38, .02):
            for j in range(n):
                t = j / n * TAU
                m.V.append((16 * sin(t) ** 3 / 17 * r, (13 * cos(t) - 5 * cos(2 * t) - 2 * cos(3 * t) - cos(4 * t) + 2) / 17 * r,
                            cara * .42 * sqrt(1 - r * r * .98)))
        for i in range(3):
            for j in range(n):
                q, s = b + i * n + j, b + i * n + (j + 1) % n
                m.Q.append((q, s, s + n, q + n, color, 1.05))
    return m.lista()


def lluvia_de_petalos(out, cam, t, x, y, fuerza, n=22):
    """cada pétalo repite su caída cada 6 s: así el bucle final no tiene costura"""
    rnd = random.Random(21)
    for i in range(n):
        f, x0, z, a, b, k = (rnd.random(), rnd.uniform(-1.9, 1.9), rnd.uniform(-.8, 1.5), rnd.random(), rnd.random(), i % 4)
        esc = rnd.uniform(.055, .095)
        if i >= n * fuerza:
            continue
        v = (t / 6 * (1 + (i % 3 == 0)) + f) % 1
        px = x + x0 + .28 * sin(TAU * (v * 2 + a)) + .25 * v
        p = (px, y + 1.55 - 3.1 * v, z - 2.3 * suave(tramo(abs(px), 1.0, .70)))         # delante de ella, no: por detrás
        proyecta(petalo_suelto(k), giro(TAU * (v * 2 + a), TAU * (v + b), TAU * v * 2), esc, p, cam, out, .5)


def lluvia_de_corazones(out, cam, t, desde, n=9):
    rnd = random.Random(8)
    for i in range(n):
        f, x0, z, k = i / n, rnd.uniform(-1.15, 1.15), rnd.uniform(-.2, 1.1), rnd.randrange(3)
        x0 += .62 if x0 > 0 else -.62                    # no taparle la cara
        esc = rnd.uniform(.055, .10)
        c = (t - desde) / 3 - f
        if c < 0:
            continue
        v = c % 1
        e = esc * rebote(v * 5) * (1 - suave((v - .75) / .25))
        if e > .004:
            proyecta(corazon(k), giro(.6 * sin(TAU * (v * 2 + f)), 0, .18 * sin(TAU * v)), e,
                     (x0 + .09 * sin(TAU * v * 2 + i), -1.15 + 1.75 * v, z), cam, out, .5)


def polvo(marcas, W, H, t, cx, fuerza):
    """motas de luz al fondo; se mueven menos que la cámara, y eso da profundidad"""
    rnd = random.Random(33)
    for i in range(int(W * H / 1100)):
        u, v, z, f, per = rnd.random(), rnd.random(), rnd.uniform(.15, .5), rnd.random(), rnd.choice((2, 3, 6))
        b = (.5 + .5 * sin(TAU * (t / per + f))) ** 3 * fuerza
        if b > .06:
            tinte = ((200, 170, 255), (255, 190, 205), (255, 220, 160))[i % 3]
            marcas.append((int(((u - cx * z * .16) % 1) * W / 2), int(v * H / 4), "*" if b > .8 else "+" if b > .5 else ".",
                           tuple(int(c * (.25 + .6 * b)) for c in tinte)))


def destellos(marcas, cam, puntos, t, semilla):
    """estallido de chispas que salen de un punto: (x, y, z), instante, cuántas, velocidad"""
    rnd = random.Random(semilla)
    for p, t0, n, vel in puntos:
        for _ in range(n):
            a, e, vida = rnd.uniform(0, TAU), rnd.uniform(-1, 1), rnd.uniform(.5, 1.3)
            v, c = vel * rnd.uniform(.4, 1), rnd.randrange(3)
            k = (t - t0) / vida
            if 0 < k < 1:
                r = v * (1 - (1 - k) ** 2)
                x, y = a_pantalla(cam, (p[0] + cos(a) * r, p[1] + sin(a) * r * .9 - .12 * k * k, p[2] + e * .2))
                col = ((255, 244, 214), (255, 190, 210), (255, 214, 120))[c]
                marcas.append((int(x / 2), int(y / 4), "*" if k < .35 else "+" if k < .65 else "." if k < .85 else "'",
                               tuple(int(q * (1 - .6 * k)) for q in col)))


# letra a mano: trazos en medias unidades; «!» = trazo recto, «/» = levantar el lápiz
ABECEDARIO = {
    "a": "8,8 6,10 2,9 0,5 2,1 5,0 8,4 8,10/!8,10 8,4/8,4 9,0 11,1", "b": "!1,18 1,1/1,6 3,10 7,9 9,5 7,1 4,0 1,2",
    "c": "8,8 6,10 2,9 0,5 2,1 6,0 9,2", "d": "8,8 6,10 2,9 0,5 2,1 5,0 8,3/!8,18 8,4/8,4 9,0 11,1",
    "e": "1,5 8,6 7,9 4,10 1,8 0,4 2,1 6,0 9,2", "f": "8,17 5,18 3,15 3,10/!3,10 3,0/!0,10 7,10",
    "g": "8,8 6,10 2,9 0,5 2,1 5,0 8,3/!8,10 8,-3/8,-3 6,-7 2,-7 0,-5", "h": "!1,18 1,0/1,6 4,10 7,9 8,6/!8,6 8,0",
    "i": "!1,10 1,3/1,3 2,0 4,1/!1,14 1.4,14.6", "j": "!4,10 4,-4/4,-4 2,-7 -1,-6/!4,14 4.4,14.6",
    "k": "!1,18 1,0/!7,10 1,4/!3,6 8,0", "l": "!1,18 1,3/1,3 2,0 4,1",
    "m": "!1,10 1,0/1,7 3,10 5,9 6,6/!6,6 6,0/6,7 8,10 10,9 11,6/!11,6 11,0", "n": "!1,10 1,0/1,6 4,10 7,9 8,6/!8,6 8,0",
    "o": "4,10 1,8 0,5 1,2 4,0 7,2 8,5 7,8 4,10", "p": "!1,10 1,-7/1,6 3,10 7,9 9,5 7,1 4,0 1,2",
    "q": "8,8 6,10 2,9 0,5 2,1 5,0 8,3/!8,10 8,-7", "r": "!1,10 1,0/1,6 3,9 6,10", "s": "7,8 4,10 1,8 2,6 6,4 7,2 4,0 0,1",
    "t": "!3,16 3,3/3,3 4,0 7,1/!0,10 7,10", "u": "!1,10 1,4/1,4 2,0 5,0 8,4/!8,10 8,4/8,4 9,0 11,1", "v": "!0,10 4,0 8,10",
    "w": "!0,10 3,0 6,9 9,0 12,10", "x": "!0,10 8,0/!8,10 0,0", "y": "!0,10 4,1/8,10 3,-5 0,-7", "z": "!0,10 8,10 0,0 8,0",
    "A": "!0,0 6,17 12,0/!2,6 10,6", "B": "!1,0 1,17/1,17 6,17 8,13 6,9 1,9/1,9 7,9 10,5 7,0 1,0",
    "C": "11,14 7,17 2,15 0,8 2,2 7,0 11,3", "D": "!1,0 1,17/1,17 7,16 11,8 7,1 1,0", "E": "!9,17 1,17 1,0 9,0/!1,9 8,9",
    "F": "!9,17 1,17 1,0/!1,9 7,9", "G": "11,14 7,17 2,15 0,8 2,2 7,0 11,3/!11,3 11,8 7,8", "H": "!1,17 1,0/!10,17 10,0/!1,9 10,9",
    "I": "!2,17 2,0", "J": "!7,17 7,4/7,4 5,0 2,0 0,3", "K": "!1,17 1,0/!10,17 1,7/!4,10 10,0", "L": "!1,17 1,0 9,0",
    "M": "!0,0 2,17 7,5 12,17 14,0", "N": "!1,0 1,17 10,0 10,17", "O": "6,17 2,15 0,8 2,2 6,0 10,2 12,8 10,15 6,17",
    "P": "!1,0 1,17/1,17 7,17 10,13 7,8 1,8", "Q": "6,17 2,15 0,8 2,2 6,0 10,2 12,8 10,15 6,17/!7,4 12,-2",
    "R": "!1,0 1,17/1,17 7,17 10,13 7,9 1,9/!5,9 10,0", "S": "9,14 6,17 2,15 2,11 6,9 9,6 9,2 5,0 0,3",
    "T": "!0,17 11,17/!5,17 5,0", "U": "!1,17 1,5/1,5 3,0 7,0 10,5/!10,5 10,17", "V": "!0,17 5,0 10,17",
    "W": "!0,17 4,0 7,14 11,0 14,17", "X": "!0,17 10,0/!10,17 0,0", "Y": "!0,17 5,8 10,17/!5,8 5,0", "Z": "!0,17 10,17 0,0 10,0",
    "0": "5,17 1,14 0,8 1,3 5,0 9,3 10,8 9,14 5,17", "1": "!0,13 4,17 4,0", "2": "1,13 4,17 8,15 8,11 0,0/!0,0 9,0",
    "3": "1,15 5,17 8,14 7,10 3,9/3,9 8,8 9,4 5,0 0,2", "4": "!7,0 7,17 0,5 10,5", "5": "!8,17 2,17 1,10/1,10 5,11 9,8 8,2 4,0 0,2",
    "6": "8,16 3,12 0,5 3,0 7,1 9,5 6,9 1,6", "7": "!0,17 9,17 3,0", "8": "5,9 1,13 5,17 9,13 5,9 0,4 5,0 10,4 5,9",
    "9": "9,11 6,8 2,9 0,13 3,17 7,16 9,11 6,0", ".": "!0,0 .5,.6", ",": "!1,1 0,-3", "!": "!1,17 1,5/!1,0 1.4,.6", "¡": "!1,10 1,-6/!1,14 1.4,14.6",
    "?": "0,14 4,17 8,14 7,10 4,7/!4,7 4,5/!4,0 4.4,.6", "¿": "8,-4 4,-7 0,-4 1,0 4,3/!4,3 4,5/!4,10 4.4,10.6", "-": "!0,6 6,6",
    "'": "!0,17 0,13", "&": "10,0 2,12 4,17 7,14 1,6 1,1 5,0 10,7", ":": "!0,1 .4,1.6/!0,8 .4,8.6", "+": "!0,6 8,6/!4,10 4,2",
    "♥": "8,12 4,16 0,12 1,6 8,0 15,6 16,12 12,16 8,12",
}
ACENTOS = {"\u0301": "!-1,0 2,4", "\u0300": "!-2,4 1,0", "\u0303": "-4,1 -2,3 1,1 4,3",
           "\u0308": "!-3,1 -2.6,1.6/!3,1 3.4,1.6", "\u0302": "!-3,0 0,4 3,0"}
CORAZONES = ("<3", "\u2764", "\U0001f496", "\U0001f497", "\U0001f493", "\U0001f495", "\U0001f498", "\U0001f49d", "\U0001f49e")


def letras(texto):
    """separa las tildes de su letra y convierte en ♥ los demás corazones, emojis incluidos"""
    for corazon_ in CORAZONES:
        texto = texto.replace(corazon_, "♥")
    return unicodedata.normalize("NFD", texto.replace("\ufe0f", ""))


def caligrafia(texto):
    """convierte un texto en trazos [(es_corazón, [(x, y)…])] y su ancho total"""
    trazos, x = [], 0.0

    def escribe(codigo, dx, dy, corazon_=False):
        ancho = 0.0
        for t in codigo.split("/"):
            pts = [tuple(float(v) for v in p.split(",")) for p in t.lstrip("!").split()]
            ancho = max(ancho, max(p[0] for p in pts))
            if t[0] != "!":
                pts = curva(pts, (len(pts) - 1) * 6 + 1)
            trazos.append((corazon_, [(px + dx + (py + dy) * .16, py + dy) for px, py in pts]))
        return ancho

    for c in letras(texto):
        if c in ACENTOS and trazos:
            escribe(ACENTOS[c], x - ancho / 2 - 3.2, 19.5 if alta else 12.5)
        elif c == " ":
            x += 7
        elif c in ABECEDARIO:
            alta = c.isupper()
            ancho = escribe(ABECEDARIO[c], x, 0, c == "♥")
            x += ancho + 3.2
    return trazos, max(1.0, x - 3.2)


RENGLON = 27                                             # de una línea a otra; las mayúsculas miden 17


@lru_cache(maxsize=4)
def compone(texto, W, H):
    """reparte la dedicatoria en una, dos o tres líneas, lo que deje la letra más grande → (escala, [(trazos, ancho)…])"""
    palabras, escala, baja = texto.split(), 0, tramo(H, 240, 120)      # si la ventana es baja, el texto ocupa más
    anchos = [caligrafia(p)[1] for p in palabras]
    for n, hueco in ((1, lerp(.125, .22, baja)), (2, lerp(.25, .33, baja)), (3, lerp(.29, .36, baja))):
        if n > len(palabras):
            break
        ancho, tramos = min((max(sum(anchos[a:b]) + 10.2 * (b - a - 1) for a, b in tramos), tramos) for tramos in
                            ([*zip((0, *cortes), (*cortes, len(palabras)))] for cortes in combinations(range(1, len(palabras)), n - 1)))
        k = min(W * .88 / ancho, H * hueco / (17 + RENGLON * (n - 1)))
        if k > 1.15 * escala:                            # otra línea, solo si compensa
            escala, lineas = k, tramos
    return escala, [caligrafia(" ".join(palabras[a:b])) for a, b in lineas]


def escribe_texto(out, texto, W, H, avance, t):
    """dibuja la dedicatoria trazo a trazo, como con un pincel de luz"""
    k, lineas = compone(texto, W, H)
    g = max(1.2, 1.75 * k)
    trazos = [(W / 2 - (ancho + 1.5) * k / 2, H * .925 - RENGLON * k * (len(lineas) - 1 - j), ancho, es_corazon, tr)
              for j, (trs, ancho) in enumerate(lineas) for es_corazon, tr in trs]
    total = sum(hypot(q[0] - p[0], q[1] - p[1]) for *_, tr in trazos for p, q in zip(tr, tr[1:]))
    queda = total * avance
    for x0, y0, ancho, es_corazon, tr in trazos:
        for p, q in zip(tr, tr[1:]):
            l = hypot(q[0] - p[0], q[1] - p[1]) or 1e-6
            if queda <= 0:
                return
            f = min(1.0, queda / l)
            queda -= l
            q = (lerp(p[0], q[0], f), lerp(p[1], q[1], f))
            late = 1 + .06 * sin(TAU * t / 1.5) if es_corazon else 1
            ax, ay, bx, by = x0 + p[0] * k, y0 - p[1] * k * late, x0 + q[0] * k, y0 - q[1] * k * late
            n = hypot(bx - ax, by - ay) or 1e-6
            ux, uy = (bx - ax) / n * g * .5, (by - ay) / n * g * .5
            ax, ay, bx, by = ax - ux, ay - uy, bx + ux, by + uy
            color = rgb(0xff4c6c) if es_corazon else bytes(int(lerp(a, b, (p[0] / ancho))) for a, b in zip(rgb(0xfff4ea), rgb(0xffb4cc)))
            out.append((0, ax - uy, ay + ux, bx - uy, by + ux, bx + uy, by - ux, ax + uy, ay - ux, color))
            if es_corazon and avance >= 1:               # al terminarlo, se rellena
                a, b = x0 + sum(x for x, _ in tr) / len(tr) * k, y0 - 7 * k * late
                out.append((-1, a, b, ax, ay, bx, by, bx, by, rgb(0xe01c44)))


# ══════════════════════════════════════════════════════════════════════
#  8 · EL GUION
# ══════════════════════════════════════════════════════════════════════
class T:
    """cuándo pasa cada cosa, en segundos"""
    CAE, TALLO, FLOR = .3, 1.5, 3.2                      # cae un corazón · brota el tallo · se abre la rosa
    RAMO, PAPEL, LAZO = 7.2, 12.7, 14.3                  # crecen las demás · papel · lazo
    CHICA, OJOS = 16.6, 19.3                             # aparece ella, con los ojos cerrados · los abre
    OFRECE, COGE, SUELTA = 20.9, 23.0, 23.9              # se lo acercan · lo coge · la mano se retira
    ABRAZA, HUELE, MIRA = 24.1, 27.0, 29.6               # se lo lleva al pecho · lo huele · sonríe
    TEXTO, BUCLE, FIN = 31.4, 34.5, 40.5                 # dedicatoria · los últimos 6 s se repiten


CASA, TALLA = (-1.70, -.20, .55), .54                    # dónde crece el ramo y su tamaño respecto a ella


def pose_ramo(t):
    """(posición, giro sobre sí mismo, inclinación hacia delante, inclinación lateral)"""
    x, y, z = clave(t, (T.CHICA + 1.6, CASA), (T.OFRECE, (-1.64, -.18, .60)), (T.COGE - .3, (-.94, -.68, .74)),
                    (T.SUELTA + .1, (-.88, -.74, .76)), (T.ABRAZA + 1.7, (.02, -1.26, .60)), (T.HUELE, (.02, -1.26, .60)),
                    (T.HUELE + 1.2, (.03, -.99, .60)), (T.MIRA - .2, (.03, -.99, .60)), (T.MIRA + .9, (.02, -1.18, .58)))
    yaw = clave(t, (T.TALLO, -.9), (T.RAMO, .5), (T.PAPEL, TAU - .5), (T.CHICA - .2, TAU))
    pitch = clave(t, (T.FLOR - .4, .10), (T.RAMO - .6, .98), (T.RAMO + .2, .98), (T.RAMO + 3.4, .46), (T.PAPEL, .40),
                  (T.CHICA + 2, .24), (T.SUELTA, .27), (T.ABRAZA + 1.7, .32))
    roll = clave(t, (T.CHICA + 1, 0), (T.OJOS, .10), (T.COGE, .17), (T.ABRAZA + 1.7, -.10))
    return (x, y + .010 * sin(TAU * t / 3 + .4), z), yaw, pitch, roll + .010 * sin(TAU * t / 6)


def encuadre(t, W, H):
    """la cámara: centro (x, y), alto y ancho mínimo del plano"""
    c, flor_ = CASA[0], CASA[1] + .92 * TALLA * cos(pose_ramo(t)[2])
    x, y, alto, ancho = clave(
        t, (T.TALLO, (c, -.50, 1.75, .5)),               # el suelo vacío
        (T.FLOR, (c, -.10, 1.30, .5)),                   # el capullo
        (T.FLOR + 1.8, (c, flor_, .74, .5)),             # primer plano de la rosa
        (T.RAMO, (c, flor_, .70, .5)),
        (T.RAMO + 3.7, (c, -.43, 2.20, 1.8)),            # el ramo entero
        (T.CHICA, (c, -.43, 2.20, 1.8)),
        (T.CHICA + 2.3, (-.90, -.33, 2.30, 3.35)),       # aparece ella
        (T.OFRECE, (-.86, -.36, 2.28, 3.25)),
        (T.COGE, (-.46, -.60, 2.72, 2.95)),              # la entrega
        (T.SUELTA + .2, (-.42, -.62, 2.72, 2.95)),
        (T.ABRAZA + 1.7, (0, -.78, 2.92, 1.9)),          # lo abraza
        (T.HUELE, (0, -.78, 2.92, 1.9)),
        (T.HUELE + 1.3, (0, -.30, 1.75, 1.6)),           # primer plano: lo huele
        (T.MIRA + .3, (0, -.30, 1.75, 1.6)),
        (T.TEXTO + .8, (0, -.44, 2.34, 1.9)))            # plano final
    return camara(W, H, x, y, alto, ancho)


def decorado():
    """las mallas pesadas se construyen una vez por proceso"""
    if not hasattr(decorado, "listo"):
        decorado.listo = Ramo(), Chica()
    return decorado.listo


def escena(t, W, H, texto):
    """pinta el instante t y devuelve (lienzo, marcas): píxeles + caracteres sueltos"""
    ramo, chica = decorado()
    out, marcas, lz = [], [], Lienzo(W, H)

    pos, yaw, pitch, roll = pose_ramo(t)
    R, cam = giro(yaw, pitch, roll), encuadre(t, W, H)

    # ── acto 1: cae un corazón y de él brota la rosa ──
    cx, suelo = CASA[0], CASA[1] + (CUELLO - .5) * TALLA * cos(pitch)
    if T.CAE < t < T.TALLO + .5:
        c = tramo(t, T.CAE, T.TALLO)
        y, e = lerp(.9, suelo + .06, c ** 1.7), .085 * (1 - suave(tramo(t, T.TALLO - .05, T.TALLO + .35)))
        if e > .002:
            proyecta(corazon(0), giro(t * 5), e, (cx, y, CASA[2]), cam, out, .6)
        for i in range(1, 13 if c < 1 else 1):           # la estela
            y = lerp(.9, suelo + .06, max(0, c - i * .028) ** 1.7)
            a, b = a_pantalla(cam, (cx + .02 * sin(y * 25), y, CASA[2] - .1))
            g = 1.3 * (1 - i / 13)
            out.append((-1, a - g, b - g, a + g, b - g, a + g, b + g, a - g, b + g, ROJA[int(44 * (1 - i / 13))]))
    if t > T.TALLO - .1:
        ramo.pinta(out, cam, pos, TALLA, R, t)

    # ── acto 2: ella y la mano que regala ──
    luz = suave(tramo(t, T.CHICA + .2, T.CHICA + 1.9))
    if luz > 0:
        ella = []
        chica.pinta(ella, cam, t, (pos, pitch, roll))
        if luz < 1:                                      # sale poco a poco de la oscuridad
            funde(ella, luz)
        out += ella
    llega, se_va = tramo(t, T.CHICA + .5, T.CHICA + 1.9), tramo(t, T.SUELTA, T.SUELTA + 1.5)
    if 0 < llega and se_va < 1:                          # al soltarlo, la mano se queda donde estaba y se aparta
        p, _, a, b = pose_ramo(min(t, T.SUELTA))
        mano_que_regala(out, cam, (p, a, b), max(1 - suave(tramo(llega, .72, 1)), suave(se_va * 3.5)),
                        2.1 * (1 - suave(llega)) + 2.6 * suave(tramo(se_va, .12, 1)) ** 1.3)

    # ── ambiente ──
    lluvia_de_petalos(out, cam, t, clave(t, (T.CHICA, CASA[0]), (T.ABRAZA + 1.7, 0)), -.45,
                      clave(t, (T.RAMO + 1, 0), (T.PAPEL, .35), (T.OJOS, .35), (T.HUELE, .6), (T.TEXTO, 1)))
    if t > T.ABRAZA + 1:
        lluvia_de_corazones(out, cam, t, T.ABRAZA + 1)
    lz.pinta(out)

    # ── dedicatoria: la imagen se funde a negro por abajo y encima se escribe ──
    k = suave(tramo(t, T.TEXTO - .4, T.TEXTO + .8))
    if k > 0 and texto:
        escala, lineas = compone(texto, W, H)
        arriba = H * .945 - (17 + RENGLON * (len(lineas) - 1)) * escala
        lz.atenua(arriba - H * .14, arriba, 1, 1 - .92 * k)
        lz.atenua(arriba, H, 1 - .92 * k, 1 - .97 * k)
        rotulo = []
        escribe_texto(rotulo, texto, W, H, suave(tramo(t, T.TEXTO, T.BUCLE - .5)), t)
        lz.pinta(rotulo)

    polvo(marcas, W, H, t, cam[4], suave(tramo(t, .2, 1.6)))
    lazo_ = aplica(R, (0, (CUELLO + .16) * TALLA, .4 * TALLA))
    destellos(marcas, cam, [((cx, suelo + .05, CASA[2]), T.TALLO, 26, .42),                 # el corazón toca el suelo
                            ((cx, CASA[1] + .35, CASA[2] + .3), T.RAMO - .9, 34, .52),      # la rosa se abre del todo
                            (tuple(p + q for p, q in zip(CASA, lazo_)), T.LAZO + .75, 44, .75),
                            ((-.10, .02, .8), T.OJOS + .12, 26, .80)], t, 5)                # ella abre los ojos
    return lz, marcas


# ══════════════════════════════════════════════════════════════════════
#  9 · DE PÍXELES A CARACTERES
# ══════════════════════════════════════════════════════════════════════
# Tinta que deja cada carácter ASCII (del espacio a la ~) en una rejilla de 2×4, medida sobre
# Menlo, SF Mono y Monaco. Con esto se elige la letra por su forma y no solo por lo oscura que es.
CIFRAS = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
TINTAS = (
    "0000000034ej9b4588oo000036EHID6459IsiSdf82TrsQ3cb6HeHSee45de00001ct5u25fd05s3tf511uuno11007awz1100"
    "0097l80000kl000000b865082ss3b099BPPAbb55mq9udhda8AtegfeafCaDfa08ovyL06dcFjaBf97cFkEzabef6Anb70abCB"
    "DEccc9zElHc400ed985500fc97k8008mtn0100ffuu0000m8nt1099bBh75269DJHFhd44uvHI66e8HEEEfa7gB8A87ff5BCAA"
    "f7deGgCaeecgEgA6608fBbAG8f66GFBB66ddjkjkdd7b2z8yf767LpGz6860x0z5df88USJH6686ZyBX68bbAzzzbad9BEHd60"
    "bbAzzEbtf8DDGC67bdGbaGfbhhlnfh3366xwzybb66xwvu4466LLOO7766xvxy7766zxhh33eg7CB8gg9in8n8fh80t14q0bhb"
    "5p5pgg33rr5500000000nna214000000kpAIcb90HqAyda00mkz67e09oHzCbc00noKt9d2jCnr45100ptzCuz90Gqvv6658kb"
    "clbf0cfl1tjl90wlHv67i4hegh6e00ByFI8900tqvv6600pozyaa00uqzyya00ouzBbw00pqw19300ogoyca30Hhv42e00ihxB"
    "bb00iivu4400ooNN7700ljvw7700jiuus800huseee2kejng4n35bgbg6cj2hhepm500b1is00")
HUELLA = [[CIFRAS.index(c) / 28.5 for c in TINTAS[i * 8:i * 8 + 8]] for i in range(95)]
COBERTURA = [0.0] * 32 + [sum(h) / 8 * 28.5 / 61 * .5307 for h in HUELLA] + [0.0] * 129
BORDES = [ord(c) - 32 for c in " .,:;'`\"-_~^=+|/\\()[]{}<>!iljtfrJLT7YVv?cs1xzCFXPUDbdpqgyoeuam4]AMWN#%&$@8"]
RAMPA = " ..,,::;;~+=<>i!lcrvxznsoCJYeaZmqpwkhdbXU0QOA#%&8$WMB@@"
DENSA = bytes(ord(RAMPA[int((v / 255) ** .8 * (len(RAMPA) - 1) + .5)]) for v in range(256))
GRANO = [random.Random(k).randrange(-13, 14) for k in range(4096)]            # rompe las zonas lisas
MEDIO_BLOQUE = 1                                         # código interno para «▀»


@lru_cache(maxsize=None)
def letra_por_forma(patron):
    """patrón de 8 zonas (2 bits cada una) → carácter ASCII cuya tinta se le parece más"""
    zonas = [((patron >> 2 * i) & 3) / 3 for i in range(8)]
    return 32 + min(BORDES, key=lambda g: sum((a - b) ** 2 for a, b in zip(zonas, HUELLA[g])))


class Renderer:
    """Lienzo → rejilla de (carácter, color de letra, color de fondo) → secuencias ANSI"""

    def __init__(self, cols, rows, modo="ascii", luz=.70, term=None, x0=0, y0=0, colores=24):
        self.cols, self.rows, self.modo, self.luz = cols, rows, modo, luz
        self.term, self.x0, self.y0, self.colores = term, x0, y0, colores
        self.prev, self.fila, self.sgr_f, self.sgr_b = None, 0, {}, {}

    # ───────── convert: elegir letra y colores de cada celda ─────────
    def convert(self, lz, marcas=()):
        cols, rows, buf, luz, paso = self.cols, self.rows, lz.buf, self.luz, self.cols * 6
        glyph = bytearray(b" " * (cols * rows))
        fg, bg = array("I", bytes(4 * cols * rows)), array("I", bytes(4 * cols * rows))
        vacio, grano, densa, n = bytes(6), GRANO, DENSA, -1
        for y in range(rows):
            o = y * 4 * paso
            r0, r1, r2, r3 = (buf[o + k * paso:o + (k + 1) * paso] for k in range(4))
            if not (any(r0) or any(r1) or any(r2) or any(r3)):
                n += cols
                continue
            for x in range(cols):
                n += 1
                i = x * 6
                a, b, c, d = r0[i:i + 6], r1[i:i + 6], r2[i:i + 6], r3[i:i + 6]
                if a == vacio and b == vacio and c == vacio and d == vacio:
                    continue
                aR, aG, aB, bR, bG, bB = a; cR, cG, cB, dR, dG, dB = b
                eR, eG, eB, fR, fG, fB = c; gR, gG, gB, hR, hG, hB = d
                if self.modo == "bloques":
                    glyph[n] = MEDIO_BLOQUE
                    fg[n] = (aR + bR + cR + dR >> 2) << 16 | (aG + bG + cG + dG >> 2) << 8 | aB + bB + cB + dB >> 2
                    bg[n] = (eR + fR + gR + hR >> 2) << 16 | (eG + fG + gG + hG >> 2) << 8 | eB + fB + gB + hB >> 2
                    continue
                # brillo de las 8 zonas: mitad «valor», mitad luminancia, para que el rojo no se apague
                la = (max(aR, aG, aB) * 2 + (aR * 77 + aG * 150 + aB * 29 >> 8)) // 3
                lb = (max(bR, bG, bB) * 2 + (bR * 77 + bG * 150 + bB * 29 >> 8)) // 3
                lc = (max(cR, cG, cB) * 2 + (cR * 77 + cG * 150 + cB * 29 >> 8)) // 3
                ld = (max(dR, dG, dB) * 2 + (dR * 77 + dG * 150 + dB * 29 >> 8)) // 3
                le = (max(eR, eG, eB) * 2 + (eR * 77 + eG * 150 + eB * 29 >> 8)) // 3
                lf = (max(fR, fG, fB) * 2 + (fR * 77 + fG * 150 + fB * 29 >> 8)) // 3
                lg = (max(gR, gG, gB) * 2 + (gR * 77 + gG * 150 + gB * 29 >> 8)) // 3
                lh = (max(hR, hG, hB) * 2 + (hR * 77 + hG * 150 + hB * 29 >> 8)) // 3
                hi, lo = max(la, lb, lc, ld, le, lf, lg, lh), min(la, lb, lc, ld, le, lf, lg, lh)
                mR = (aR + bR + cR + dR + eR + fR + gR + hR) / 8
                mG = (aG + bG + cG + dG + eG + fG + gG + hG) / 8
                mB = (aB + bB + cB + dB + eB + fB + gB + hB) / 8
                oscura = False
                if hi - lo < 40 + (hi >> 3):             # zona lisa: letra según densidad
                    l = (la + lb + lc + ld + le + lf + lg + lh >> 3) + grano[(x * 37 + y * 101) & 4095]
                    g, R, G, B = densa[0 if l < 0 else 255 if l > 255 else l], mR, mG, mB
                else:                                    # borde: letra según forma
                    corte, R, G, B, k = hi + lo >> 1, 0, 0, 0, 0
                    claras = (la > corte) + (lb > corte) + (lc > corte) + (ld > corte) + (le > corte) + (lf > corte) + (lg > corte) + (lh > corte)
                    oscura = lo > 0 and claras > 4       # detalle fino sobre algo claro: se escribe con tinta oscura
                    for l, r, v, z in ((la, aR, aG, aB), (lb, bR, bG, bB), (lc, cR, cG, cB), (ld, dR, dG, dB),
                                       (le, eR, eG, eB), (lf, fR, fG, fB), (lg, gR, gG, gB), (lh, hR, hG, hB)):
                        if (l > corte) != oscura:
                            R += r; G += v; B += z; k += 1
                    R /= k; G /= k; B /= k
                    zonas = (la, lb, lc, ld, le, lf, lg, lh)
                    if oscura:
                        q, base, patron = -3.99 / (hi - lo), hi, 0
                        R *= .8; G *= .8; B *= .8
                    else:
                        q, base, patron = 3.99 / (hi - lo) * (.55 + .45 * hi / 255), lo, 0
                    for l in reversed(zonas):            # dos bits por zona
                        patron = patron << 2 | int((l - base) * q)
                    g = letra_por_forma(patron)
                if not oscura:                           # la letra se aviva: más luz y más saturación
                    v = max(R, G, B, 1)
                    q = min(2.2, .45 + 140 / v)
                    l = (R * 77 + G * 150 + B * 29) / 256
                    R = min(255, max(0, (l + (R - l) * 1.28) * q))
                    G = min(255, max(0, (l + (G - l) * 1.28) * q))
                    B = min(255, max(0, (l + (B - l) * 1.28) * q))
                # el fondo compensa la tinta: vista de lejos, la celda conserva su color real
                t = COBERTURA[g]
                w = 1 / (1 - t)
                l = (mR * 77 + mG * 150 + mB * 29) / 256
                r = ((l + (mR - l) * 1.15) * luz - t * R) * w
                v = ((l + (mG - l) * 1.15) * luz - t * G) * w
                z = ((l + (mB - l) * 1.15) * luz - t * B) * w
                glyph[n] = g
                fg[n] = int(R) << 16 | int(G) << 8 | int(B)
                bg[n] = int(limita(r, 0, 255)) << 16 | int(limita(v, 0, 255)) << 8 | int(limita(z, 0, 255))
        for x, y, c, color in marcas:                    # chispas y motas, solo donde no hay dibujo
            n = y * cols + x
            if 0 <= x < cols and 0 <= y < rows and glyph[n] == 32 and not bg[n]:
                glyph[n], fg[n] = ord(c), color[0] << 16 | color[1] << 8 | color[2]
        self.halo(glyph, fg, bg)
        return glyph, fg, bg

    def halo(self, glyph, fg, bg, radio=5, fuerza=.55):
        """resplandor: desenfoque de caja en dos pasadas, sumado a los fondos"""
        cols, rows, w, lado = self.cols, self.rows, (self.cols + 1) // 2, 2 * radio + 1

        def desenfoca(f):
            p, s, sal = [0] * radio + f + [0] * (radio + 1), sum(f[:radio + 1]), []
            for i in range(len(f)):
                sal.append(s)
                s += p[i + lado] - p[i]
            return [v / lado for v in sal]

        planos = []
        for sh in (16, 8, 0):
            filas = []
            for y in range(rows):
                f = bg[y * cols:(y + 1) * cols:2]
                filas.append([(v >> sh) & 255 for v in f] if any(f) else None)
            for _ in range(2):
                filas = [desenfoca(f) if f else None for f in filas]
                cero = [0] * w
                columnas = zip(*(f or cero for f in filas))
                filas = [list(f) for f in zip(*(desenfoca(list(c)) for c in columnas))]
            planos.append(filas)
        for y in range(rows):
            fr, fgr, fb = planos[0][y], planos[1][y], planos[2][y]
            o = y * cols
            for x in range(cols):
                q = x >> 1
                r = fr[q]
                if r or fgr[q] or fb[q]:
                    k = bg[o + x]
                    f = fuerza if k == 0 else fuerza * .3
                    r, g, b = (k >> 16) + int(r * f), (k >> 8 & 255) + int(fgr[q] * f), (k & 255) + int(fb[q] * f)
                    bg[o + x] = (r if r < 255 else 255) << 16 | (g if g < 255 else 255) << 8 | (b if b < 255 else 255)

    # ───────── draw: escribir solo lo que cambia ─────────
    def _sgr(self, capa, c):
        base = 38 if capa == "f" else 48
        r, g, b = c >> 16, c >> 8 & 255, c & 255
        if self.colores == 24:
            return f"\x1b[{base};2;{r};{g};{b}m"
        gris = (r + g + b) // 3
        if max(r, g, b) - min(r, g, b) < 12:
            n = 16 if gris < 8 else 231 if gris > 238 else 232 + (gris - 8) // 10
        else:
            n = 16 + sum(p * (0 if v < 48 else 1 if v < 115 else (v - 35) // 40) for p, v in ((36, r), (6, g), (1, b)))
        return f"\x1b[{base};5;{n}m"

    def draw(self, grid) -> int:
        """escribe solo las celdas que cambian y, de paso, una fila entera: así la pantalla se recompone sola si algo la ensucia"""
        glyph, fg, bg = grid
        out: list[str] = []
        cols, F, B = self.cols, self.sgr_f, self.sgr_b
        cur_f = cur_b = -1
        self.fila = (self.fila + 1) % self.rows
        for y in range(self.rows):
            a, b, pg = y * cols, (y + 1) * cols, None if y == self.fila else self.prev
            if pg and glyph[a:b] == pg[0][a:b] and fg[a:b] == pg[1][a:b] and bg[a:b] == pg[2][a:b]:
                continue
            ultimo = -9
            for n in range(a, b):
                if pg and glyph[n] == pg[0][n] and bg[n] == pg[2][n] and (fg[n] == pg[1][n] or glyph[n] == 32):
                    continue
                if n - ultimo > 4:
                    out.append(f"\x1b[{self.y0 + y + 1};{self.x0 + n - a + 1}H")
                    ultimo = n - 1
                for k in range(ultimo + 1, n + 1):       # huecos cortos: sale más barato repetirlos que saltar
                    c = bg[k]
                    if c != cur_b:
                        if c not in B: B[c] = self._sgr("b", c)
                        out.append(B[c]); cur_b = c
                    c = glyph[k]
                    if c != 32 and fg[k] != cur_f:
                        cur_f = fg[k]
                        if cur_f not in F: F[cur_f] = self._sgr("f", cur_f)
                        out.append(F[cur_f])
                    out.append("▀" if c == MEDIO_BLOQUE else chr(c))
                ultimo = n
        self.prev = grid
        text = "".join(out)
        if text:
            self.term.write("\x1b[?2026h" + text + "\x1b[0m\x1b[?2026l")
        return len(text)


# ══════════════════════════════════════════════════════════════════════
#  10 · TERMINAL Y REPRODUCTOR
# ══════════════════════════════════════════════════════════════════════
NEGRO = "\x1b[0;48;5;16m"


class Terminal:
    """pantalla alternativa, cursor oculto y teclado sin esperar a Intro; al salir lo deja todo como estaba"""

    def __enter__(self):
        self.fd = sys.stdin.fileno() if sys.stdin.isatty() else None
        self.antes = None
        self.talla = os.get_terminal_size()
        if os.name == "nt":
            os.system("")                                # activa las secuencias ANSI en Windows
            sys.stdout.reconfigure(encoding="utf-8")
        elif self.fd is not None:
            import termios
            import tty
            self.antes = termios.tcgetattr(self.fd)
            tty.setcbreak(self.fd)
        self.write(f"\x1b[?1049h\x1b[?25l\x1b[?7l{NEGRO}\x1b[2J\x1b]0;ramo.py — Renderer.convert() + draw()\x07")
        return self

    def __exit__(self, *_):
        self.write("\x1b[0m\x1b[2J\x1b[?7h\x1b[?25h\x1b[?1049l\x1b]0;\x07")
        if getattr(self, "agrandada", False):
            self.write(f"\x1b[8;{self.talla.lines};{self.talla.columns}t")
        if self.antes:
            import termios
            termios.tcsetattr(self.fd, termios.TCSADRAIN, self.antes)

    def agranda(self, cols, rows):
        """pide una ventana mayor (Terminal, iTerm2 y otras lo aceptan; el resto lo ignora)"""
        if self.talla.columns >= cols * .9 and self.talla.lines >= rows * .9:
            return
        self.agrandada = True
        self.write(f"\x1b[8;{max(rows, self.talla.lines)};{max(cols, self.talla.columns)}t")
        fin = time.time() + .6
        while time.time() < fin and os.get_terminal_size() == self.talla:
            time.sleep(.03)
        time.sleep(.15)

    def write(self, s):
        sys.stdout.write(s)
        sys.stdout.flush()

    def tecla(self):
        if os.name == "nt":
            import msvcrt
            return msvcrt.getwch().lower() if msvcrt.kbhit() else ""
        if self.fd is None:
            return ""
        import select
        return os.read(self.fd, 1024).decode("utf-8", "ignore").lower() if select.select([self.fd], [], [], 0)[0] else ""


def prepara_proceso():
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    if hasattr(os, "nice"):
        os.nice(12)                                      # dibujar va antes que calcular


REDONDEA_F, REDONDEA_B = bytes(v & 0xF8 for v in range(256)), bytes(v & 0xFC for v in range(256))


def fotograma(i, cols, rows, modo, luz, texto):
    """trabajo de cada proceso: calcula un fotograma entero, redondea sus colores (así cambian menos celdas) y lo comprime"""
    lz, marcas = escena(i / FPS, cols * 2, rows * 4, texto)
    glyph, fg, bg = Renderer(cols, rows, modo, luz).convert(lz, marcas)
    return zlib.compress(bytes(glyph) + fg.tobytes().translate(REDONDEA_F) + bg.tobytes().translate(REDONDEA_B), 1)


def abre(z, n):
    d, fg, bg = zlib.decompress(z), array("I"), array("I")
    fg.frombytes(d[n:5 * n])
    bg.frombytes(d[5 * n:])
    return d[:n], fg, bg


def rejilla(talla, procesos):
    """toda la ventana, salvo que sea tan grande que no dé tiempo a calcularla sobre la marcha"""
    k = min(1.0, sqrt(2600 * procesos / (talla.columns * talla.lines)))
    return int(talla.columns * k), int(talla.lines * k)


def coste(i):
    """lo que cuesta calcular el fotograma i respecto a los del final"""
    return .3 if i < T.FLOR * FPS else .45 if i < T.RAMO * FPS else 1.0


def espera(term, talla, p, pequena):
    """mientras se calculan los primeros fotogramas crece una rosa: @}-,-'--,-'--"""
    textos = [("\x1b[38;5;203m@\x1b[38;5;210m}\x1b[38;5;71m" + "".join("-,-'--"[j % 6] for j in range(1 + int(p * 33))), 36),
              ("\x1b[38;5;240mespacio pausa  ·  ← → mueve  ·  r repite  ·  q sale", 47)]
    if pequena:
        textos.append(("\x1b[38;5;180mCon la ventana más grande (o la letra más pequeña) se ve con mucho más detalle", 77))
    for k, (texto, ancho) in enumerate(textos):
        term.write(f"\x1b[{max(1, talla.lines // 2 + 2 * k)};{max(1, (talla.columns - ancho) // 2)}H{NEGRO}{texto}\x1b[0m")


class Salir(Exception):
    pass


def reproduce(args, term):
    """los fotogramas se calculan en varios núcleos a la vez, empezando siempre por los que vienen a continuación"""
    total, bucle, i = int(T.FIN * FPS), int(T.BUCLE * FPS), 0
    while True:                                          # una vuelta por cada tamaño de ventana
        talla, desde = os.get_terminal_size(), min(i, bucle)
        cols, rows = rejilla(talla, args.procesos)
        r = Renderer(cols, rows, args.modo, args.luz, term, (talla.columns - cols) // 2, (talla.lines - rows) // 2, args.colores)
        pequena, listos, pedidos, hecho = cols < 120 or rows < 36, {}, {}, 0.0
        falta = sum(coste(n) for n in range(desde, total))
        term.write(NEGRO + "\x1b[2J")
        with mp.Pool(args.procesos, prepara_proceso) as pool:
            inicio = antes = time.time()
            reloj, pausa, cambio, k = None, False, None, desde
            while True:
                for n in [n for n, pedido in pedidos.items() if pedido.ready()]:
                    listos[n] = pedidos.pop(n).get()
                    hecho += coste(n)
                while len(pedidos) < 3 * args.procesos and len(listos) + len(pedidos) < total:
                    n = next(n for tanda in (range(k, total), range(bucle, total), range(k)) for n in tanda
                             if n not in listos and n not in pedidos)
                    pedidos[n] = pool.apply_async(fotograma, (n, cols, rows, args.modo, args.luz, args.texto))
                ahora, tecla = time.time(), term.tecla()
                if "q" in tecla or tecla == "\x1b":
                    raise Salir
                if os.get_terminal_size() != talla:      # ventana nueva: se vuelve a calcular a su tamaño
                    cambio = cambio or ahora
                    if ahora - cambio > .3:
                        break
                if reloj is None:                        # se empieza cuando ya no va a tener que pararse
                    queda, dura = 1.15 * (falta - hecho) * (ahora - inicio) / max(hecho, .1), (total - desde) / FPS
                    avance = (ahora - inicio) / (3.0 if pequena else 1.0)
                    if avance > 1 and len(listos) > 9 and queda < dura:
                        reloj = ahora - desde / FPS
                        term.write(NEGRO + "\x1b[2J")
                    else:
                        espera(term, talla, min(1.0, avance, dura / max(.1, queda)), pequena)
                        time.sleep(.03)
                    antes = ahora
                    continue
                if " " in tecla:
                    pausa = not pausa
                if pausa or k not in listos:             # en pausa, o si falta por calcular, el reloj no corre
                    reloj += ahora - antes
                if "r" in tecla:
                    reloj = ahora
                saltos = tecla.count("\x1b[d") - tecla.count("\x1b[c")
                if saltos:                               # flechas: dos segundos atrás o adelante
                    reloj = min(ahora, reloj + 2 * saltos)
                antes, k = ahora, int((ahora - reloj) * FPS)
                while k >= total:
                    if args.una_vez:
                        raise Salir
                    reloj += (total - bucle) / FPS       # el final se repite sin que se note la costura
                    k -= total - bucle
                if k not in listos:
                    time.sleep(.01)
                    continue
                if k != i or r.prev is None:
                    r.draw(abre(listos[k], cols * rows))
                    i = k
                time.sleep(max(.001, 1 / FPS - (time.time() - reloj) % (1 / FPS)))


# ══════════════════════════════════════════════════════════════════════
#  11 · A VÍDEO (opcional):  la animación arriba y, debajo, el código que la está dibujando
# ══════════════════════════════════════════════════════════════════════
ANCHO, ALTO, COLS_V, FILAS_V, CELDA = 1080, 1920, 154, 77, (7, 14)
EN_PANTALLA = ((0, "def corazon("), (T.TALLO, "def tallo("), (T.FLOR, "def rosa("), (T.RAMO, "class Ramo"),
               (T.PAPEL, "def papel("), (T.LAZO, "def lazo("), (T.CHICA, "def cabeza("), (T.OJOS, "def rasgos("),
               (T.OFRECE, "def mano("), (T.COGE + .4, "def codo("), (T.ABRAZA + 1, "def melena("), (T.HUELE, "def proyecta("),
               (T.MIRA, "def lluvia_de_corazones("), (T.TEXTO, "def caligrafia("), (T.TEXTO + 2.3, "def convert("),
               (T.BUCLE + 2.6, "def draw("))


def colorea(fuente):
    """cada línea del programa como [(columna, trozo, color)], con los colores de un editor"""
    import io
    import keyword
    import tokenize
    lineas, previo = [[] for _ in range(fuente.count("\n") + 2)], ""
    for tk in tokenize.generate_tokens(io.StringIO(fuente).readline):
        tipo = tokenize.tok_name[tk.type]
        color = (0x6E738D if tipo == "COMMENT" else 0xA6DA95 if "STRING" in tipo else 0xF5A97F if tipo == "NUMBER" else
                 0x939AB7 if tipo == "OP" else 0xC6A0F6 if keyword.iskeyword(tk.string) else
                 0x8AADF4 if previo in ("def", "class") else 0xCAD3F5)
        for k, trozo in enumerate(tk.string.split("\n")):
            if trozo.strip():
                lineas[tk.start[0] - 1 + k].append((tk.start[1] if k == 0 else 0, trozo, tuple(rgb(color))))
        previo = tk.string
    return lineas


class Estudio:
    """compone cada fotograma del vídeo (uno por proceso)"""

    def __init__(self):
        import pygame
        pygame.font.init()
        ruta = pygame.font.match_font("menlo,sfnsmono,monaco,consolas,dejavusansmono,liberationmono,couriernew")
        self.pg, self.letra, self.codigo = pygame, pygame.font.Font(ruta, 12), pygame.font.Font(ruta, 20)
        self.tinta = lru_cache(maxsize=60000)(lambda c, color: self.letra.render(c, True, rgb(color)))
        self.trozo = lru_cache(maxsize=4000)(lambda s, color: self.codigo.render(s, True, color))
        with open(os.path.abspath(__file__), encoding="utf-8") as f:
            fuente = f.read()
        self.lineas = colorea(fuente)
        self.guia = [(t, next(i for i, l in enumerate(fuente.split("\n")) if l.strip().startswith(f))) for t, f in EN_PANTALLA]

    def linea(self, t):
        """por dónde va el código: baja despacio y salta con suavidad a la función que toca"""
        k = max(i for i, (t0, _) in enumerate(self.guia) if t0 <= t)
        t0, destino = self.guia[k]
        aqui = destino - 2 + 1.1 * (t - t0)
        if k == 0:
            return aqui
        ta, antes = self.guia[k - 1]
        return lerp(antes - 2 + 1.1 * (t - ta), aqui, suave((t - t0) / .8))

    def fotograma(self, t, modo, luz, texto):
        pg, (cw, ch) = self.pg, CELDA
        lz, marcas = escena(t, COLS_V * 2, FILAS_V * 4, texto)
        glyph, fg, bg = Renderer(COLS_V, FILAS_V, modo, luz).convert(lz, marcas)
        s = pg.Surface((ANCHO, ALTO))
        s.fill((24, 25, 38))
        s.fill((0, 0, 0), (0, 0, ANCHO, FILAS_V * ch))
        for n in range(COLS_V * FILAS_V):                # la terminal
            x, y = n % COLS_V * cw + 1, n // COLS_V * ch
            if bg[n]:
                s.fill((bg[n] >> 16, bg[n] >> 8 & 255, bg[n] & 255), (x, y, cw, ch))
            if glyph[n] == MEDIO_BLOQUE:
                s.fill((fg[n] >> 16, fg[n] >> 8 & 255, fg[n] & 255), (x, y, cw, ch // 2))
            elif glyph[n] != 32:
                s.blit(self.tinta(chr(glyph[n]), fg[n] & 0xF8F8F8), (x, y))
        apaga = int(255 * suave(tramo(t, T.FIN, T.FIN - .7)))
        s.fill((apaga,) * 3, (0, 0, ANCHO, FILAS_V * ch), pg.BLEND_RGB_MULT)
        arriba, barra, alto = FILAS_V * ch + 10, 46, 28  # la ventana del editor
        donde = self.linea(t)
        s.set_clip((0, arriba + barra, ANCHO, ALTO))
        for i in range(max(0, int(donde)), min(len(self.lineas), int(donde) + 32)):
            y = arriba + barra + 8 + int((i - donde) * alto)
            s.blit(self.trozo(f"{i + 1:4d}", (73, 77, 100)), (6, y))
            for col, trozo, color in self.lineas[i]:
                s.blit(self.trozo(trozo, color), (70 + col * 12, y))
        s.set_clip(None)
        s.fill((36, 39, 58), (0, arriba, ANCHO, barra))
        for k, color in enumerate(((255, 95, 86), (255, 189, 46), (39, 201, 63))):
            pg.draw.circle(s, color, (30 + 30 * k, arriba + barra // 2), 9)
        titulo = self.trozo("ramo.py — Renderer.convert() + draw()", (165, 173, 203))
        s.blit(titulo, ((ANCHO - titulo.get_width()) // 2, arriba + 11))
        return pg.image.tostring(s, "RGB")


def fotograma_de_video(pedido):
    if not hasattr(fotograma_de_video, "estudio"):
        fotograma_de_video.estudio = Estudio()
    return fotograma_de_video.estudio.fotograma(*pedido)


def exporta(args):
    os.environ["PYGAME_HIDE_SUPPORT_PROMPT"] = "1"
    try:
        import pygame  # noqa: F401
    except ImportError:
        sys.exit("Para guardar el vídeo hace falta pygame:  python3 -m pip install pygame")
    if not shutil.which("ffmpeg"):
        sys.exit("Para guardar el vídeo hace falta ffmpeg (https://ffmpeg.org)")
    ff = subprocess.Popen(["ffmpeg", "-loglevel", "error", "-y", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{ANCHO}x{ALTO}",
                           "-r", str(FPS), "-i", "-", "-c:v", "libx264", "-crf", "25", "-pix_fmt", "yuv420p",
                           "-movflags", "+faststart", args.video], stdin=subprocess.PIPE)
    total, bloque = int(T.FIN * FPS), 8 * args.procesos
    try:
        with mp.Pool(args.procesos, prepara_proceso) as pool:
            for a in range(0, total, bloque):
                pedidos = [(i / FPS, args.modo, args.luz, args.texto) for i in range(a, min(total, a + bloque))]
                for imagen in pool.map(fotograma_de_video, pedidos):
                    ff.stdin.write(imagen)
                print(f"\r  {min(100, 100 * (a + bloque) // total):3d} %", end="", flush=True)
        ff.stdin.close()
    except BrokenPipeError:
        pass                                             # ffmpeg se ha parado; ya ha dicho por qué
    except KeyboardInterrupt:
        ff.kill()
        sys.exit("\n  cancelado")
    if ff.wait():
        sys.exit(f"\n  ffmpeg no ha podido guardar {args.video}")
    print(f"\r  listo: {args.video}")


def main():
    p = argparse.ArgumentParser(description="Un ramo de flores en ASCII, calculado en 3D con Python puro.")
    p.add_argument("--texto", default="Para ti ♥", help='dedicatoria del final (por defecto: "Para ti ♥"; "" para quitarla)')
    p.add_argument("--modo", choices=("ascii", "bloques"), default="ascii", help="letras (por defecto) o medios bloques")
    p.add_argument("--luz", type=float, default=.70, help="brillo general: más bajo, más se notan las letras (.45 a 1)")
    p.add_argument("--una-vez", action="store_true", help="termina al acabar en vez de quedarse en bucle")
    p.add_argument("--colores", type=int, choices=(24, 256), help="24 = color real, 256 = terminales antiguas (se detecta solo)")
    p.add_argument("--procesos", type=int, default=max(1, mp.cpu_count() * 3 // 4), help="núcleos que usar (por defecto, tres de cada cuatro)")
    p.add_argument("--video", metavar="ramo.mp4", help="en vez de reproducirla, la guarda en vídeo vertical (pide pygame y ffmpeg)")
    args = p.parse_args()
    args.texto = " ".join(args.texto.split())
    raros = {c for c in letras(args.texto) if c not in ABECEDARIO and c not in ACENTOS and c != " "}
    if raros:
        p.error("no sé escribir a mano: " + " ".join(sorted(raros)))
    if args.video:
        return exporta(args)
    if not sys.stdout.isatty():
        sys.exit("Ejecútalo directamente en una terminal:  python3 ramo.py")
    if not args.colores:
        antigua = os.environ.get("TERM_PROGRAM") == "Apple_Terminal" and not os.environ.get("COLORTERM")
        args.colores = 256 if antigua else 24
    with Terminal() as term:
        try:
            term.agranda(200, 60)
            reproduce(args, term)
        except (KeyboardInterrupt, Salir):
            pass


if __name__ == "__main__":
    main()
