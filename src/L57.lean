import L56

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

theorem fit_interval {n:ℤ} {x y:ℝ} (hn:0≤n) (hx:0≤x) (hy:1≤y) (hu:x≤n+y) :
    ∃m:ℤ, 0≤m ∧ m≤n ∧ (m:ℝ)≤x ∧ x≤m+y:=by
  by_cases h:x≤n
  · refine ⟨⌊x⌋,Int.floor_nonneg.mpr hx,Int.floor_le_floor h |>.trans (by simp),Int.floor_le _,?_⟩
    linarith only [Int.lt_floor_add_one x,hy]
  exact ⟨n,hn,le_rfl,(le_of_not_ge h),hu⟩

theorem fit_slope {a b n:ℤ} {x y:ℝ} (hn:0≤n) (hn':0≤n+a) (hb:0≤b) (hb':0≤b+a*d')
    (hne:a=0→0<b) (hx:0≤x) (hy:1≤y) (hy':y≤d') (hu:x≤n+b+a*y):
    ∃e:ℤ,e∈({0,1}:Set ℤ) ∧ ∃m:ℤ,0≤m ∧ m≤n+a*e ∧ (m:ℝ)≤x ∧ x≤m+b+a*(y-e):=by
  have go(e:ℤ) (he:e∈({0,1}:Set ℤ)) (h:0≤n+a*e) (hu':1≤b+a*(y-e)):
      ∃e:ℤ,e∈({0,1}:Set ℤ) ∧ ∃m:ℤ,0≤m ∧ m≤n+a*e ∧ (m:ℝ)≤x ∧ x≤m+b+a*(y-e):=by
    obtain ⟨m,h₁,h₂,h₃,h₄⟩:=fit_interval h hx hu' (by push_cast;linarith only [hu])
    exact ⟨e,he,m,h₁,h₂,h₃,by linarith only [h₄]⟩
  rcases lt_trichotomy 0 a with h|h|h
  · exact go 0 (by simp) (by simpa using hn)
      (by push_cast;linarith only [show (0:ℝ)≤b by exact_mod_cast hb,
        one_le_mul_of_one_le_of_one_le (show (1:ℝ)≤a by exact_mod_cast (show 1≤a by omega)) hy])
  · subst a
    exact go 0 (by simp) (by simpa using hn) (by simpa using (show (1:ℝ)≤b by
      exact_mod_cast (show 1≤b by have :=hne rfl;omega)))
  refine go 1 (by simp) (by simpa using hn') ?_
  have hh:(a:ℝ)≤ -1:=by exact_mod_cast (show a≤ -1 by omega)
  have hc:(0:ℝ)≤b+(a:ℝ)*d':=by exact_mod_cast hb'
  push_cast
  linarith only [hh,hc,mul_le_mul_of_nonpos_left hy' (by linarith only [hh]: (a:ℝ)≤0)]

end Oda.Concrete.Smooth

