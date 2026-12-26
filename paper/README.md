# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for lattice tetrahedron volumes in {0,...,n}^3. | Sections 1, 2, 3, 4, 8 | 8 s |
| `paper/figures/make_architecture.py` | Generate Section 1 Discovery and Proof Architecture schematic. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate wide Page-1 hero graphic: top-10 volume spectrum and sharpness crossover. | not named in the text | 1 s |
| `paper/figures/make_spectrum_gaps.py` | Generate body figure: full spectrum gap structure (n=2..5) and 21-polynomial taxonomy. | not named in the text | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `88e6a516f848123e7b55f87af69c300c0929c7a5feb35642f1bc23d889676596`; of this copy: `a9b8e8295fcca24f5df9741f0b281ee5eabcaeb8758cf2e80f4ce421160a43f4`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
