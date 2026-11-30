# veryl-lec

Logic equivalence checker for [Veryl](https://veryl-lang.org/) modules. It proves that two versions of a module behave the same, or shows an input on which they differ.

## Installation

```
cargo install veryl-lec
```

The SMT solver [Bitwuzla](https://github.com/bitwuzla/bitwuzla/releases) (tested with 0.11.0) must be in `PATH` as `bitwuzla`.

## Usage

veryl-lec also runs as `veryl lec`. Exit status: 0 = equivalent, 1 = not equivalent, 2 = error or undecided.

### Every changed file

```
veryl-lec
```

Compares every `.veryl` file changed since HEAD with its HEAD version.

### One file

```
veryl-lec src/alu.veryl
```

Compares the HEAD version of the file with the one in the working tree.

### Two files

```
veryl-lec old/alu.veryl alu.veryl
```

Compares the module of the first file (ref) with that of the second (impl).

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
