import K125

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Awning
variable {H:ℤ} (R:S.Awning v w i j h k g H n c d')
include R
theorem lost_left (hz:S.Near z i j) (A:S.Tight z i j h m x) (W:S.Spring i h l k b)
    (hd:H+d'≤1) : False := by
  obtain ⟨rfl,rfl,rfl,hc,hb,hbc,rfl⟩ := R.lost_form hz A W hd
  obtain ⟨t,ht,ht',hu,hc'⟩ : ∃t:ℤ,1≤t ∧ t≤2 ∧ t≤b ∧ 2≤c*t := by
    by_cases he:2≤c
    · exact ⟨1,le_rfl,by omega,hb,by omega⟩
    have h₁ : c=1 := by omega
    rw [h₁,mul_one] at hbc;exact ⟨2,by omega,le_rfl,hbc,by omega⟩
  exact A.excl (R.band W (by omega) hu (by omega)) (R.double W ht hu hc')
    (by have := hz.high h;omega) (by omega)

theorem good_unit (hz:S.Near z i j) (A:S.Tight z i j h m x) (hk:S.sl k x=0) :
    S.Pos i j h k 1 2 1 0 := by
  have h₀ : ¬ S.Pos i j h k 1 2 0 1 := by
    intro P
    have := (A.fixed P ((S.sl_iff _).mp A.real.1 h)).2
    omega
  by_contra! hn
  rcases R.coeff hz with hc|hd
  · obtain ⟨l,b,W⟩ := R.costly hc hn
    have hb := W.cost hz.high;have := hz.high i;have := hz.high h;have := hz.high k
    have hb' := pos_of_mul_pos_left (show 0<b*S.D z k by omega) (show 0≤S.D z k by omega)
    apply R.lost_left hz A W
    by_contra! he
    exact h₀ (R.band W le_rfl hb'.le (by rw [mul_zero];omega))
  obtain ⟨l,b,W⟩ := R.swap.costly hd (fun P=>h₀ P.swap)
  have hb := W.cost hz.high;have := hz.high i;have := hz.high k;have := hz.high h
  have hb' := pos_of_mul_pos_left (show 0<b*S.D z h by omega) (show 0≤S.D z h by omega)
  apply R.lost_right hz A W
  by_contra! he
  exact hn (R.swap.band W le_rfl hb'.le (by rw [mul_zero];omega)).swap
end Awning

end Oda.Concrete.Smooth

