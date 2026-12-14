# 3SUM: exponent `126398285000000001/65840191000000000`

`Submission.lean` proves
`Race.bound : EndStatement.ThreeSum.SolvedInTime ((126398285000000001 : Rat) / 65840191000000000)`,
that is, 3SUM solved in time `n^(126398285000000001/65840191000000000)` on a word RAM. The
exponent sits exactly `1/65840191000000000` above the meter `126398285/65840191 ≈
1.9197739721` of the width-budget argument, and is discharged by xgbtxy's
`Boost.WidthBudget.above_meter`, which proves attainability for every rational strictly above
that meter; the meter itself is not attained by this argument. It improves on the previous
record `76033/39605 ≈ 1.9197828557` by about `8.9 × 10^-6`.

Almost none of this is new here. The 14-letter alphabet and the transform are Tao He's, the
substrate is Max Petersen's, the width-varying argument is xgbtxy's, and the certificate
machinery, the interval tools and the ternary construction are as credited below. What this
repository adds is a change of one structural parameter: the proof builds its cover at
`l = c·m`, which puts every rate constant on a grid of `c/1.2 × 10^8` bits per alphabet
letter, and `c` is lowered from 120 to 2. That makes the grid sixty times finer; every rate
constant was then recomputed on it from the proof's own certificates, which lowers the
exponent floor of `Boost.WidthBudget.above_meter` from `2106643/1097334` to
`126398285/65840191`. No lemma, definition or argument was added, and the alphabet, the
transform and the substrate are untouched. `NOTICE` records the chain in full.

## What changed

The parent is xgbtxy's submission as vendored in
[bigospeedrun/verifier PR #361](https://github.com/bigospeedrun/verifier/pull/361) at
`submissions/3sum/xgbtxy-width-budget`, which reached `76033/39605`.

Rate constants in this development appear as exponents `2^(R·l)` over words of
`Cone.length m = 120000000·m` letters, with the block built at `l = c·m`. A rate `R` therefore
costs `R·c/1.2 × 10^8` bits per letter: at `c = 120` the grid is `10^-6` bits per letter, and
every rate constant is an integer on that grid. Several of the constants that matter are
pinned against it with no integer slack — `Schedule.potential_bits` caps the input rate from
above and the bank branch of `Bulk.charge` pins the meter rate from below — so the reachable
exponent is set by where the real values of the certificates fall between grid points.

Setting `c = 2` refines the grid sixty-fold. Every rate constant was recomputed at the new
grid from its own certificate rather than rescaled:

- `Submission/Boost/CoverNumbers.lean` — the six `Bits.Box` interval certificates
  `source_numeric`, `output_numeric`, `splits_numeric`, `edges_numeric`, `pure_numeric` and
  `mixed_numeric` are restated at `c = 2`, each at the extremal admissible value (the
  neighbouring integer fails). The box evaluation itself is unchanged, so `decide +kernel`
  costs what it did before.
- `Submission/Boost/DeformRates.lean` — the exact rational caps `bank_cap_check` and
  `near_cap_check` are restated at `c = 2`, again extremal.
- `Submission/Boost/Block.lean` — the `Cover` and `Kernel` rate fields take the values that
  follow from those certificates through the same constraint chain: prime `82507702`, fibers
  `49172685`, total `131680386`, source `82740965`, splits `33335020`, bank `126398281` and
  near `11385208`.
- `Submission/Boost/Schedule.lean` and `Submission/Boost/Solve.lean` — the input rate becomes
  `65840191` (`steps l n = n.log2 / (65840191·l) + 1`) and the meter rate `126398285`
  (`meter l j = 2^(126398285·l·j)`), so the quotient, and hence the exponent floor, is
  `126398285/65840191`.
- The derived literals move with them: `2^l` overhead pads `126398284` and `11385211` in
  `Charge.lean`, `Conv.lean`, `Routing.lean`, `Tensor.lean`, `TensorTime.lean` and
  `TensorBounds.lean`, the `Schedule.cost` route's `126398286`, and the edge literal
  `165015404`, which must be exactly twice the prime rate.
- The moment order rises from `4000000` to `197520584`, which is what
  `Schedule.potential_bits` needs once the one-unit margin has to absorb the non-`m`
  remainder. It is exponent-free: the moment order does not enter the time budget.
- Three hypotheses that bound the cover index from below were raised to match the smaller
  `l`: `edge_scale` in `Submission/Boost/Cover.lean` from `0 < m` to `1 < m`, and
  `budget_bound` and its callers in `Submission/Boost/DeformBounds.lean` and
  `Submission/Boost/Deform.lean` from `1 ≤ m` to `47 ≤ m`. Both are harmless, since the cover
  and kernel are produced under `∀ᶠ m in atTop`.

`Submission.lean` states the new exponent, with xgbtxy's proof term
`Boost.WidthBudget.above_meter (by norm_num)` unchanged, and `manifest.json`'s `bound` field
matches it.

That is 34 files: `Submission.lean`, `manifest.json`, and 32 under `Submission/Boost/` —
`Batch`, `Block`, `Charge`, `Conv`, `Cover`, `CoverBuild`, `CoverEdges`, `CoverFibers`,
`CoverMoments`, `CoverNumbers`, `CoverRank`, `Deform`, `DeformBounds`, `DeformRates`,
`Deliver`, `PairChoices`, `PairContraction`, `PairSelect`, `Prune`, `Result`, `Routing`,
`Schedule`, `Search`, `SearchMath`, `SearchRows`, `SearchTests`, `Slots`, `Solve`, `Tensor`,
`TensorBounds`, `TensorTime` and `WidthBudget`. Each changed `.lean` file carries an added
`Modified December 2026` notice after its existing copyright header, and every pre-existing
copyright and attribution line was kept.

The letter statistics are untouched: `label`, `weight`, `mult`, `counts`, `ends`, `splits` and
`Cone.length 1 = 120000000` in `Submission/Boost/Cone.lean` are structural, not rates, and
neither `120000000` nor the `1200` in `counts` is a scale factor. Nothing under
`Submission/ThreeSum` or `Submission/ThreeSumApsp` changed — 95 files of inherited substrate,
which is rate-agnostic. `Submission/EndStatement.lean` is byte-identical to
`challenges/3sum-apsp/EndStatement.lean` in bigospeedrun/verifier; its SHA-256 is
`4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`, the hash recorded in the
verifier's `3sum` profile. The dependency pins are unchanged.

Two header lines in `Submission.lean` are kept as a record of earlier states and do not
describe this copy. One, by pompompur-in, says that the entry point only was changed and that
no other file is changed; the notice immediately below it supersedes that. The other is
xgbtxy's own line naming the floor his module reaches, whose rate constants the retune
rewrote, so it now reads `126398285/65840191` where it was written as `2106643/1097334`; the
notice below it records the change.

`README.md`, `NOTICE` and `LICENSE` are new in this repository. The upstream submission
directory carries none of the three — it holds only `Submission/`, `Submission.lean` and
`manifest.json` — and its Apache-2.0 license text and notice text sit inside the trailing
comment block of `Submission.lean`. That comment block is unchanged. `LICENSE` reproduces the
same Apache-2.0 text, and `NOTICE` reproduces the notice text together with the attributions
that live only in file headers. `lakefile.toml`, `lean-toolchain` and `lake-manifest.json` are
local build scaffolding rather than part of the vendored submission, which contains none of
them; they pin the toolchain and Mathlib revision of the verifier's `3sum` profile (see
Rebuild).

## Credits

Everything below predates this repository. The chain is as recorded in `Submission.lean`'s
attribution headers and in `NOTICE`.

- **Anthropic** — the original benchmark and the Lean statement. The unchanged
  `Submission/EndStatement.lean` and the files under `Submission/ThreeSumApsp` are
  Copyright (c) 2026 Anthropic, PBC (Apache-2.0); per the verifier's own NOTICE the statement
  comes from
  [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/e1a4e6508154ea59f030480661590a9fe3018011),
  `3sum-apsp/EndStatement.lean`, commit `e1a4e6508154ea59f030480661590a9fe3018011`.
- **Josh Alman and Virginia Vassilevska Williams** — the paper the statement formalizes,
  "Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs".
- **Max Petersen (@mvp593)** — the Lean substrate this proof is built on:
  [mvp593/math](https://github.com/mvp593/math/tree/38f05b9eeec5ea9491bd31ed9270068eb155f87e),
  commit `38f05b9eeec5ea9491bd31ed9270068eb155f87e`. His copyright line is carried by the
  inherited files.
- **Tao He** — the 14-letter alphabet and the transform (the files under `Submission/Boost`),
  and the exponent `191979/100000`:
  [HtBest/3sum-bound](https://github.com/HtBest/3sum-bound/tree/9b0d229f6eacd1619711d93566b55174b3b48526),
  commit `9b0d229f6eacd1619711d93566b55174b3b48526`.
- **Noah Stokes** — the certificate and the interval evaluator.
- **Wang Jiong-han** — the weighted cache and the interval tools.
- **c0ldzy17 and floration** — the ternary construction.
- **Joshua Wharton and Hrishik Sai Bojnal** — further work carried in this chain.
- **xgbtxy** — `Submission/Boost/WidthBudget.lean`, the width-varying argument: it fixes the
  input magnitude parameter and then enlarges the digit width, which proves attainability of
  every rational strictly above the meter and so reaches the floor rather than a point above
  it. `Boost.WidthBudget.above_meter` is the theorem that discharges the bound stated here.
  Submitted as
  [bigospeedrun/verifier PR #361](https://github.com/bigospeedrun/verifier/pull/361),
  `submissions/3sum/xgbtxy-width-budget`; per its own header, prepared with OpenAI Codex
  (GPT-6, Codex harness).
- **pompompur-in** — the refinement of the rate grid from `l = 120·m` to `l = 2·m` and the
  recomputation of the rate constants on it, described above.

All of the above is Apache-2.0. `LICENSE` carries the license text, which is also in the
trailing comment of `Submission.lean`; `NOTICE` carries the notice text and the attributions.

## Rebuild

The toolchain and Mathlib revision are pinned: `lean-toolchain` is `leanprover/lean4:v4.33.1`,
and `lakefile.toml` requires Mathlib4 at revision
`0df444a360eaa60ab8c11dca51a86af692955474`. These are the pins of the verifier's `3sum`
profile (`profiles/direct.json` and `profiles/anthropic-lake-manifest.json` in
bigospeedrun/verifier), which supplies the lakefile and toolchain the vendored submission does
not carry. With those in place, run

```sh
lake exe cache get
lake build
```

`Submission.lean` prints the transitive axiom audit for `Race.bound`.
