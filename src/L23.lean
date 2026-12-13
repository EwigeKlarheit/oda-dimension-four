import L22

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

def val (S:Smooth V I) (p:R4) (i:I) := (S.height i:ℝ)-S.normal i p

def pack (S:Smooth V I) (p:R4) (i:I) := 2*(S.height i:ℝ)-S.normal i p

omit [Fintype I] in
theorem val_int (S:Smooth V I) (i:I) (x:L4) : S.val (embed x) i=S.sl i x :=by
  simp [val,sl,normal,extend_at]

omit [Fintype I] in
theorem pack_int (S:Smooth V I) (i:I) (x:L4) : S.pack (embed x) i=S.D x i :=by
  simp [pack,D,normal,extend_at]

omit [Fintype I] in
theorem val_reflect (S:Smooth V I) (p:R4) (x:L4) (i:I) :
    S.val (p-embed x) i=S.pack p i-S.sl i x :=by
  simp [val,pack,normal,extend_at,sl];ring

omit [Fintype I] in
theorem val_shift (S:Smooth V I) (p d:R4) (u:ℝ) (i:I) :
    S.val (p+u • d) i=S.val p i-u*S.normal i d :=by
  simp [val];ring

omit [Fintype I] in
theorem pack_shift (S:Smooth V I) (p d:R4) (u:ℝ) (i:I) :
    S.pack (p+u • d) i=S.pack p i-u*S.normal i d :=by
  simp [pack];ring

omit [Fintype I] in
theorem val_hull (S:Smooth V I) (p:R4) :
    p∈hull V ↔ ∀i,0≤S.val p i :=by simp [val,normal,S.exact_hull]

theorem rear_emit (S:Smooth V I) (i:I) (f:R4 →ₗ[ℝ] ℝ)
    {p:R4} (hp:∀j,S.Flank i j → 0≤S.val p j) :
    ∃v:V,S.level i v=0 ∧ f p ≤ f (embed v.val) + S.val p i * f (embed (S.step v i)):=by
  classical
  obtain ⟨v,hv,ht⟩ := Collar.support_base S i f
  refine ⟨v,hv,?_⟩
  have hu : f p - f (embed v.val) ≤ (bank S i).r p * f (embed (S.step v i)) := by
    rw [Collar.chart_eval S p v f,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    apply add_le_of_nonpos_left
    apply Finset.sum_nonpos
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    by_cases h:S.level j v=0
    · rw [bank_real]
      exact mul_nonpos_of_nonneg_of_nonpos (hp j ⟨hn.symm,v,hv,h⟩) (ht j hn)
    simp [step,mt (S.level_zero j v).mpr h]
  rw [bank_real] at hu
  unfold val;linarith only [hu]

theorem half_hull (S:Smooth V I) (i:I) {p:R4}
    (hi:0≤S.val p i) (hi':S.val p i≤1) (hp:∀j,S.Flank i j → 0≤S.val p j) : p∈hull V:=by
  apply (S.exact_hull p).mpr;intro l
  obtain ⟨v,_,hv⟩:=S.rear_emit i (S.normal l) hp
  have hb:S.normal l (embed v.val) ≤ S.height l := (S.exact_hull _).mp (vertex v) l
  have ht:S.normal l (embed (v.val+S.step v i)) ≤ S.height l:=
    (S.exact_hull _).mp (one_site.mp (S.unit_site v i)) l
  rw [map_add,map_add] at ht
  rcases le_total 0 (S.normal l (embed (S.step v i))) with h|h
  · exact hv.trans ((add_le_add_right (mul_le_of_le_one_left h hi') _).trans ht)
  exact hv.trans ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hi h)).trans hb)

end Oda.Concrete.Smooth

