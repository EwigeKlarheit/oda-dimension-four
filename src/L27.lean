import L26

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar.Pad
open OdaXII Oda.Assembly
variable {I J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

theorem by_support
    (top:∀ f:R4 →ₗ[ℝ] ℝ, ∃x,P.holds A x ∧ ∀p,P.body A p→ f p ≤ f (embed x)) :
    P.Integral A := by
  constructor
  · intro p hp X
    obtain ⟨x,hx,he⟩:=top (extend X.n)
    exact ⟨x,hx,by rw [← X.at_int];exact add_le_add_right (he _ hp) _⟩
  intro p hp i he X
  let f:=extend X.n
  let R:=A i
  obtain ⟨b,_,hb⟩:=top f
  let m:=1+|f (embed b)-f p|
  have hm : f (embed b)-f p < m := by unfold m; linarith [le_abs_self (f (embed b)-f p)]
  have hm' : 0 ≤ m := by unfold m;positivity
  obtain ⟨x,hx,hf⟩:=top (f-m • extend R.n)
  specialize hf p hp
  specialize hb _ (P.real_of_int _ hx)
  have hh : R.r (embed x) = R.s x := R.at_int _
  change R.r p=0 at he
  unfold Row.r at he hh
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hf
  have he' : R.s x=0 := by
    by_contra hw
    have hu : (1:ℝ) ≤ (R.s x:ℝ) := by exact_mod_cast (show 1 ≤ R.s x from
      Int.add_one_le_iff.mpr (lt_of_le_of_ne (hx.2 i) (Ne.symm hw)))
    have hh' : 1 ≤ extend R.n (embed x) - extend R.n p := by linarith
    have hd := le_mul_of_one_le_right hm' hh'
    linarith
  rw [he',Int.cast_zero] at hh
  have heq : f p ≤ f (embed x) := by nlinarith
  exact ⟨x,hx,he',by rw [← X.at_int];exact add_le_add_right heq _⟩

end Oda.Concrete.Planar.Pad

