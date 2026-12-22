# Experiment 01 — Agrippa's 1533 Planetary Magic Squares (Cologne First Edition)

- **Lean 4 Proof:** [`AgrippaMagicSquares.lean`](./AgrippaMagicSquares.lean) (0 errors, 0 `sorry`s, zero dependencies)
- **Soufflé Datalog Checker:** [`magic_squares.dl`](./magic_squares.dl) (standard open-source Datalog: `souffle -D- magic_squares.dl`)
- **Primary Witness:** Heinrich Cornelius Agrippa, *De Occulta Philosophia* (Cologne, 1533), Book II, Ch. XXII, leaves `n162`–`n166` (fol. CLIII, *Tabula Lunae*)

## Key Findings
1. **Six planetary tables verify cleanly** (`Saturn 3×3` through `Mercury 8×8`), along with all Hebrew gematria checksums (`Agiel`/`Zazel = 45`, `Nakhiel = 111`, `Sorath`/`Neron Qesar = 666`, `Graphiel`/`Bartzabel = 325`, `Kedemel = 175`, `Tiriel = 260`, `Hasmodai = 369`).
2. **493-year-old typesetter bug caught on fol. CLIII (*Tabula Lunae*, 9×9):** Cell `[0, 7]` (Row 1, Col 8) is printed `45` instead of `54`—and the Hebrew table (*Tabula Lunae in notis Hebraicis*) printed directly below copied the exact same `מה` (`45`) transposition. Row 1 and Column 8 drop from `369` to `360`; flipping `45 → 54` restores every row, column, and diagonal to `369` (total `3321`).
3. **Uniqueness (`loshu_unique_up_to_D4`):** Exhaustively proves all normal `3×3` magic squares of `1..9` have center `5` and are one of the 8 $D_4$ symmetries of the 165 BCE Han Dynasty *Lo Shu*.

```bash
lean AgrippaMagicSquares.lean
```
