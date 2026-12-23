/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos1076FourLean

/-!
# Erdős Problem 1076, `ex₃(n, F₄) ~ n² / 6`: proof

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1076

theorem erdos_1076.variants.four :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 :=
  Erdos1076Four.erdos_1076_four

end Erdos1076
