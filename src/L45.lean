import L44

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

theorem disk_three (a b c u v x y t m:ℝ)
    (h₀:0≤t) (h₁:t≤1) (hx:0≤x) (hy:0≤y) (he:x+y≤m+c*t)
    (ha:0≤a) (hb:0≤a+b) (hu:0≤a+u*m) (hv:0≤a+v*m)
    (hu':0≤a+b+u*(m+c)) (hv':0≤a+b+v*(m+c)) :
    0≤a+b*t+u*x+v*y :=by
  let k:=min 0 (min u v)
  have ek:k=0∨k=u∨k=v:=by
    rcases le_total 0 (min u v) with h|h
    · exact .inl (min_eq_left h)
    simp only [k,min_eq_right h]
    rcases le_total u v with hh|hh
    · exact .inr (.inl (min_eq_left hh))
    exact .inr (.inr (min_eq_right hh))
  have edges:0≤a+k*m ∧ 0≤a+b+k*(m+c):=by
    rcases ek with h|h|h
    · simpa only [h,zero_mul,add_zero] using (And.intro ha hb)
    · rw [h];exact ⟨hu,hu'⟩
    rw [h];exact ⟨hv,hv'⟩
  have km:k≤0:=min_le_left _ _
  have ku:k≤u:=le_trans (min_le_right _ _) (min_le_left _ _)
  have kv:k≤v:=le_trans (min_le_right _ _) (min_le_right _ _)
  linarith only [mul_nonneg edges.1 (sub_nonneg.mpr h₁),mul_nonneg edges.2 h₀,
    mul_le_mul_of_nonpos_left he km, mul_le_mul_of_nonneg_right ku hx,mul_le_mul_of_nonneg_right kv hy]

end Oda.Concrete.Smooth

