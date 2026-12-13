import K43

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem rail_point {p : R4} {A B : ℝ} (hp : S.Faced i j t s p)
    (hx : x∈S.plank i j t s)
    (hmin : ∀ y∈S.plank i j t s,
      0≤A*((S.sl h y:ℝ)-S.sl h x)+B*((S.sl k y:ℝ)-S.sl k x))
    (hA : 0≤A) (hB : 0≤B) (he : (bank S h).r p < S.sl h x) :
    0≤A*((bank S h).r p-S.sl h x)+B*((bank S k).r p-S.sl k x) := by
  have hf := M.axis_cut hp hx he
  rcases hB.eq_or_lt with hb|hb
  · obtain ⟨y,hy,hy'⟩ := hf
    have hh : (S.sl h y:ℝ)<S.sl h x := by exact_mod_cast hy'
    have ha : A=0 := by
      by_contra! ha
      have hm := hmin y hy
      rw [← hb,zero_mul,add_zero] at hm
      exact (mul_neg_of_pos_of_neg (hA.lt_of_ne ha.symm) (sub_neg.mpr hh)).not_ge hm
    rw [ha,← hb];simp
  obtain ⟨a,b,ha',hb',ha,hb₀,hl,he'⟩ := slope hx hmin hA hb hf
  have hv := M.rail_ineq hp ha' hb' ha hb₀.le (by omega) hl
  apply nonneg_of_mul_nonneg_right _ (show 0<(b:ℝ) by exact_mod_cast hb₀)
  have hu := mul_le_mul_of_nonpos_right he' (sub_neg.mpr he).le
  linarith only [mul_nonneg hB hv,hu]

theorem rail_cost {p : R4} {A B : ℝ} (hp : S.Faced i j t s p)
    (hx : x∈S.plank i j t s)
    (hmin : ∀ y∈S.plank i j t s,
      0≤A*((S.sl h y:ℝ)-S.sl h x)+B*((S.sl k y:ℝ)-S.sl k x))
    (hA : 0≤A) (hB : 0≤B) :
    0≤A*((bank S h).r p-S.sl h x)+B*((bank S k).r p-S.sl k x) := by
  rcases lt_or_ge ((bank S h).r p) (S.sl h x) with he|he
  · exact M.rail_point hp hx hmin hA hB he
  rcases lt_or_ge ((bank S k).r p) (S.sl k x) with hf|hf
  · rw [add_comm]
    exact M.swap.rail_point hp hx (fun y hy=>by rw [add_comm];exact hmin y hy) hB hA hf
  exact add_nonneg (mul_nonneg hA (sub_nonneg.mpr he)) (mul_nonneg hB (sub_nonneg.mpr hf))

end Board

end Oda.Concrete.Smooth

