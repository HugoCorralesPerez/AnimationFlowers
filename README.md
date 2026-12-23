# AnimationFlowers

Un ramo de flores que crece en la terminal, dibujado con letras y calculado en 3D con Python puro.

![Una rosa se abre, crece un ramo de flores, una mano se lo ofrece a una chica, ella lo abraza y aparece escrito «Para ti ♥»](imagenes/vista-previa.gif)

No hay vídeo de partida, ni imágenes, ni librerías que instalar: cada pétalo es una superficie 3D que se gira, se ilumina y se convierte en caracteres en cada fotograma.

## Verlo en tu terminal

Es un solo archivo. Con Python 3.9 o posterior:

```bash
curl -O https://raw.githubusercontent.com/HugoCorralesPerez/AnimationFlowers/main/ramo.py
python3 ramo.py
```

Cuanto más grande sea la ventana, más detalle: lo ideal son unas 200 columnas por 60 filas, con la letra pequeña. Si cambias el tamaño a mitad, se vuelve a calcular sola.

Está probado en macOS con Python 3.9. En Linux debería funcionar igual; en Windows no está probado.

| Tecla | Qué hace |
| --- | --- |
| espacio | pausa |
| ← → | dos segundos atrás o adelante |
| `r` | desde el principio |
| `q` o Esc | salir |

## Con tu dedicatoria

```bash
python3 ramo.py --texto "Para Lucía ❤️"
```

Admite tildes, eñes y corazones, y reparte las frases largas en varias líneas.

| Opción | Qué hace |
| --- | --- |
| `--texto "…"` | cambia la dedicatoria del final; con `""` no aparece |
| `--modo bloques` | dibuja con medios bloques de color en lugar de letras |
| `--luz 0.9` | brillo general, de 0.45 a 1 (por defecto, 0.70) |
| `--una-vez` | termina al acabar, en vez de repetir el final |
| `--colores 256` | para terminales sin color real (se detecta solo) |
| `--procesos 4` | núcleos que usa (por defecto, tres de cada cuatro) |
| `--video ramo.mp4` | la guarda en vídeo en vez de reproducirla |

## En vídeo

[`ramo.mp4`](ramo.mp4) es la animación entera: 40 segundos en vertical, sin sonido, con el código que la está dibujando debajo. Para generar la tuya hacen falta pygame y [ffmpeg](https://ffmpeg.org):

```bash
python3 -m pip install pygame
python3 ramo.py --texto "Para Lucía ❤️" --video lucia.mp4
```

## Cómo funciona

![Detalle a tamaño real: la chica huele el ramo, y se distinguen los caracteres que forman la cara y las flores](imagenes/de-cerca.png)

1. **Las flores** son fórmulas. Hay rosas, peonías, margaritas, girasoles, lirios y hortensias; el ramo tiene 32, y cada una sabe cuándo le toca salir.
2. **El guion** (la clase `T`) dice en qué segundo pasa cada cosa, y `escena()` coloca la cámara, el ramo, la chica y las manos en ese instante.
3. **El motor 3D** proyecta las caras con perspectiva, las ilumina y las pinta de atrás adelante en un lienzo con 2 × 4 puntos por carácter.
4. **`Renderer.convert()`** busca para cada celda la letra cuya forma más se parece a lo que hay debajo, y ajusta los colores de letra y fondo para que de lejos se conserve el original.
5. **`Renderer.draw()`** escribe en la terminal solo lo que cambia de un fotograma al siguiente.

Varios procesos calculan los fotogramas por adelantado mientras otro los enseña a 30 por segundo.

La rosa parte de la ecuación de Paul Nylander.

## Licencia

[MIT](LICENSE): puedes usarlo, modificarlo y compartirlo conservando el aviso de autoría.
