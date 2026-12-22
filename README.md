# Theurgia Library — Formal Verification & Computational Philology (Lean 4)

A growing collection of zero-dependency **Lean 4** formal proofs auditing primary-source Renaissance, medieval, and ancient mathematical tables directly from open holding-library scans.

- **Library:** [library.theurgia.org](https://library.theurgia.org)
- **Dossiers:** [theurgialibrary.substack.com](https://theurgialibrary.substack.com)
- **YouTube:** [@theurgiaorg](https://www.youtube.com/@theurgiaorg)

---

## Experiments Index

| # | Experiment | Core Result | Status |
|---|---|---|---|
| **01** | [`experiments/01_agrippa_1533_magic_squares`](./experiments/01_agrippa_1533_magic_squares) | Verified all 7 planetary tables in Agrippa's 1533 Cologne *De Occulta Philosophia*; **caught a 493-year-old printer transposition (`54 → 45`) on fol. CLIII** (*Tabula Lunae*, duplicated into the Hebrew table `מה`); proved $D_4$ uniqueness of the 165 BCE *Lo Shu* & Hebrew gematria checksums. | ✓ Lean 4 (0 `sorry`) |
| **02** | [`experiments/02_medieval_geomancy_gf2`](./experiments/02_medieval_geomancy_gf2) | Formalized medieval geomancy (*ʿIlm al-Raml* / *De Geomantia*) over $\mathbb{F}_2^4$; universally proved across all `65,536` charts that an **odd-parity Judge is mathematically impossible** (`8,192` charts per even Judge). | ✓ Lean 4 (0 `sorry`) |

| **03** | [`experiments/03_sefer_yetzirah_combinatorics`](./experiments/03_sefer_yetzirah_combinatorics) | Formalized *Sefer Yetzirah* as a late-antique combinatorics spec (`3+7+12`, `231` Gates $K_{22}$, **Eulerian necessity of SY 2:4's directed `462`-arc wheel**, `2!..7!` & `22!` factorials, and the `66`-entry `Olam × Shanah × Nefesh` tensor). | ✓ Lean 4 (0 `sorry`) |

### Planned Research Tracks
- **03:** Executable Ramon Llull (*Ars Magna*) & Giordano Bruno (*De Umbris Idearum*) combinatorial wheels
- **04:** John Dee's Enochian tables (*Liber Loagaeth* / *Heptarchia Mystica*) extraction-rule verification
- **05:** *Picatrix* / Bonatti / Lilly electional astrology as formal satisfiability proofs

---

## Verify Everything Locally (Zero Dependencies)

Requires only [Lean 4](https://lean-lang.org/):

```bash
git clone https://github.com/pdeschain/theurgia-lean4-proofs.git
cd theurgia-lean4-proofs
lean experiments/01_agrippa_1533_magic_squares/AgrippaMagicSquares.lean
lean experiments/02_medieval_geomancy_gf2/GeomancyGF2.lean
lean experiments/03_sefer_yetzirah_combinatorics/SeferYetzirahCombinatorics.lean
```

Every `.lean` file in `experiments/` is automatically verified on every push via GitHub Actions with a strict zero-`sorry` gate.
