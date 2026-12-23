# Rebuild the paper

From `one-saved-read` with CPython 3.12 run

```text
python3.12 -m venv build/paper-env
build/paper-env/bin/python -m pip install --require-hashes --only-binary=:all: -r paper/requirements.txt
build/paper-env/bin/python -B paper/build.py --check
```

The install uses pinned wheel hashes for macOS and Linux on arm64
and x86-64. For an offline build supply a populated wheel directory
to pip with `--no-index --find-links /path/to/wheels`. Proof replay
needs no Python.

[Build](build.py) lays out the [article](article.py) and [figures](drawings.py)
using [local fonts](layout.py). [Table 1](measurements.py) checks the
grid, logical charges, 2,090 samples and medians in the [five archived
runs](../audit/stable). [Verification](verify.py) checks the byline,
bookmarks, embedded fonts, [references](references.py), links to the
indexed source modules and selected extracted text. The last check
compares the entire result with [paper.pdf](../paper.pdf) in memory.
It does not contact external sites.

To write a working copy with page diagnostics, use
`build/paper-env/bin/python -B paper/build.py --draft build/draft.pdf`.
A draft permits overflow. Running the builder with neither flag writes
a checked `paper.pdf` and changes the source inventory if the bytes
differ.

## Fonts

The unmodified font files are distributed under the SIL Open Font
License 1.1. Each directory includes the corresponding notice.

| Family and source revision | Notice |
| --- | --- |
| [Adobe Source Serif](https://github.com/adobe-fonts/source-serif/tree/80d3f8894c09c937bebfa9011247d2e1c79fd6f4/TTF) | [OFL](fonts/source-serif/LICENSE.md) |
| [Adobe Source Sans](https://github.com/adobe-fonts/source-sans/tree/6ff242b93a9b863cbe55a27630e0d2d26bcc11de/TTF) | [OFL](fonts/source-sans/LICENSE.md) |
| [Adobe Source Code Pro](https://github.com/adobe-fonts/source-code-pro/tree/803b7e23ec97ae58b6232ea76519a76d428ba268/TTF) | [OFL](fonts/source-code-pro/LICENSE.md) |
| [Noto Sans Math](https://github.com/google/fonts/tree/823468bd7825152bce2b8fd2cf740432ad2fce8d/ofl/notosansmath) | [OFL](fonts/noto-sans-math/OFL.txt) |
