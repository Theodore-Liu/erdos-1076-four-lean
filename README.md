# Erdős Problem 1076 in Lean: ex₃(n, F₄) ~ n²/6 (Brown, Erdős, Sós 1973)


A Lean 4 proof of `Erdos1076.erdos_1076.variants.four` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/1076.lean)
(commit `f7c94ead`), one of the statements of
[Erdős Problem 1076](https://www.erdosproblems.com/1076):

| formal-conjectures declaration | statement | proof here |
|---|---|---|
| `Erdos1076.erdos_1076.variants.four` | `(fun n ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ n ^ 2 / 6` | `Erdos1076Four.erdos_1076_four` (`Erdos1076FourLean/Basic.lean`) |

`ex n 4` is the largest number of triples on `n` labelled vertices such that no 4 vertices span
2 or more of the triples. So the theorem says that this number is asymptotic to `n²/6`.

**Source of the mathematics.** The result is due to W. G. Brown, P. Erdős and V. T. Sós, *Some
extremal problems on r-graphs*, in *New Directions in the Theory of Graphs* (Academic Press,
1973), 53-63. The mathematics is not ours; this repository contributes the Lean proof, by the
standard argument:

- upper bound: two distinct triples of an admissible family share at most one vertex, so the
  2-subsets of the triples are pairwise disjoint and `3 |H| ≤ C(n, 2)`;
- lower bound: the triples `{a, b, c}` of distinct elements of `ℤ/nℤ` with `a + b + c = 0`.
  Two of the points determine the third, so the family is admissible, and every pair `{a, b}`
  with `-(a + b) ∉ {a, b}` (all but at most `n` pairs) lies in one of its triples, so
  `3 |T| ≥ C(n, 2) - n`.

Together, `|ex n 4 - n²/6| ≤ n/2` for `n ≥ 1` (`ex_abs_sub_le`), which gives the asymptotic.

The proof uses no `native_decide` and only the axioms `propext`, `Classical.choice`,
`Quot.sound`.

## Earlier Lean work

We found no earlier Lean proof of `erdos_1076.variants.four`. At the pinned commit
formal-conjectures states it with `sorry`. We checked the Palomar registry, formal-conjectures
pull requests and issues, and a GitHub code search (2026-12-23) for `erdos_1076` and
`Erdos1076`: [plby/lean-proofs](https://github.com/plby/lean-proofs) proves the main statement
`erdos_1076` (the negative answer for `k ≥ 5`), not this variant, and the other hits are statements
with `sorry` or axioms. GitHub code search does not index every repository, so this is what we
checked, not a proof of priority.

## Layout

- `Challenge.lean`: definitions copied verbatim from formal-conjectures and the statement
  (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos1076FourLean/Defs.lean`: the same definitions as `Challenge.lean`.
- `Erdos1076FourLean/Basic.lean`: the proof.
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statement
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«1076»)
python3 scripts/check_upstream.py fc
python3 scripts/check_defs_text.py fc
```

`check_upstream.py` compiles the proof module inside the formal-conjectures checkout with this
repository's definitions replaced by the upstream file, and checks
`example : type_of% @Erdos1076.erdos_1076.variants.four := @Erdos1076Four.erdos_1076_four` and
`#print axioms`. `check_defs_text.py` checks that every definition in `Defs.lean` and
`Challenge.lean` and the statement in `Challenge.lean` occur character for character in the
upstream files.

## Verification output

See `VERIFICATION.md` (axioms: `propext`, `Classical.choice`, `Quot.sound` only).

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement between the
formal and informal statements was checked mechanically; the author reviewed the proof repository
and the verification results but did not audit the statements line by line by hand. Jingze Liu is
responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions and statement are from formal-conjectures (Apache-2.0, The
Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
