import Pairwalls

/-! The local two-row minors are bounded by 1. A forbidden diagonal
crossing would pivot to an edge of projected step 2 on the nearer wall. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

namespace Walls
variable [Fintype I] (W U : S.Walls z)

omit [Fintype I] in
theorem step_eval (v : V) (i : I) :
    S.normal W.a (embed (S.step v i)) = -(W.g v i:ℝ) := by
  rw [normal,g,S.speed_eval,neg_neg]

theorem straight (v : V) (i j : I) (h : S.level W.a v = 1)
    (hi : W.g v i = -1) (hj : W.g v j = 1) :
    -1 ≤ U.g v i + U.g v j ∧ U.g v i + U.g v j ≤ 1 := by
  obtain ⟨t,ht,he⟩ := S.descend v h i hi
  obtain ⟨_,he'⟩ := S.pivot v t h ht i j hi
    (show 0 < W.g v j by omega) he
  have hw := congrArg (S.normal U.a) he'
  change _ = S.normal U.a (_ + (W.g v j:ℝ) • _) at hw
  rw [hj, Int.cast_one,one_smul,map_add,U.step_eval,U.step_eval,U.step_eval] at hw
  have hu : (U.g t j:ℝ) = U.g v i + (U.g v j:ℝ) := by linarith
  have heq : U.g t j = U.g v i + U.g v j := by exact_mod_cast hu
  rw [←heq]
  exact U.unit t j

theorem opposite (v : V) (i j : I) (hi : W.g v i = -1) (hj : W.g v j = 1) :
    -1 ≤ U.g v i + U.g v j ∧ U.g v i + U.g v j ≤ 1 := by
  classical
  have hn : S.level W.a v ≠ 0 := by
    intro h
    rw [W.axis v i h] at hi
    split at hi <;> omega
  have hn' : S.level W.b v ≠ 0 := by
    intro h
    have hh := W.swap.axis v j h
    rw [W.swapped,hj] at hh
    split at hh <;> omega
  by_cases h : S.level W.a v = 1
  · exact W.straight U v i j h hi hj
  have h' : S.level W.b v = 1 := by
    have := W.box v; have := W.depth v;omega
  rw [add_comm (U.g v i)]
  exact W.swap.straight U v j i h' (by rw [W.swapped,hj]) (by rw [W.swapped,hi];omega)

theorem minor (v : V) (i j : I) :
    -1 ≤ W.g v i * U.g v j - W.g v j * U.g v i ∧
      W.g v i * U.g v j - W.g v j * U.g v i ≤ 1 := by
  have wi := W.unit v i
  have wj := W.unit v j
  have ui := U.unit v i
  have uj := U.unit v j
  have h₁ := W.opposite U v i j
  have h₂ := W.opposite U v j i
  have h₃ := U.opposite W v i j
  have h₄ := U.opposite W v j i
  have ha : W.g v i = -1 ∨ W.g v i = 0 ∨ W.g v i = 1 := by omega
  have hb : W.g v j = -1 ∨ W.g v j = 0 ∨ W.g v j = 1 := by omega
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    rw [ha,hb] <;> simp only [neg_mul,one_mul,zero_mul] <;> omega

end Walls
end Oda.Concrete.Smooth
