# Verification output (2026-12-23, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
   73 ./Challenge.lean
    4 ./Erdos1076FourLean.lean
  224 ./Erdos1076FourLean/Basic.lean
   63 ./Erdos1076FourLean/Defs.lean
   25 ./Solution.lean
  389 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema (python3 jsonschema)
schema errors: 0
$ lake build
Build completed successfully (only `Challenge.lean` uses `sorry`).
$ lake env lean <file with #print axioms>
'Erdos1076.erdos_1076.variants.four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1076Four.erdos_1076_four' depends on axioms: [propext, Classical.choice, Quot.sound]
$ ./scripts/verify-comparator.sh
Running con-ron kernel on solution
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0   (3m36.853s)
$ python3 scripts/check_defs_text.py <formal-conjectures>
OK   Erdos1076FourLean/Defs.lean: def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Pro
OK   Erdos1076FourLean/Defs.lean: noncomputable def extremalNumber (n r : ℕ) (P : Finset (Fins
OK   Erdos1076FourLean/Defs.lean: noncomputable def configurationExtremalNumber (n r v e : ℕ) 
OK   Erdos1076FourLean/Defs.lean: noncomputable abbrev ex (n k : ℕ) : ℕ :=
OK   Challenge.lean: def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Pro
OK   Challenge.lean: noncomputable def extremalNumber (n r : ℕ) (P : Finset (Fins
OK   Challenge.lean: noncomputable def configurationExtremalNumber (n r v e : ℕ) 
OK   Challenge.lean: noncomputable abbrev ex (n k : ℕ) : ℕ :=
OK   theorem erdos_1076.variants.four :
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: 9 declarations compared, 0 differ
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos1076FourLean/Basic.lean: rc=0
  #print axioms Erdos1076Four.erdos_1076_four: [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos1076.erdos_1076.variants.four := @Erdos1076Four.erdos_1076_four
UPSTREAM CHECK PASS
```

## What this does and does not establish

- The package builds; `Solution.lean` proves `Erdos1076.erdos_1076.variants.four` with the statement of `Challenge.lean`, and
  `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.
- Comparator: the con-ron, nanoda and Lean default kernels all accept the solution
  ("Your solution is okay!").
- Statement match with formal-conjectures: the textual check passes for every definition and the
  statement, and the proof compiled against the upstream file proves the upstream declaration
  (`type_of%`).
