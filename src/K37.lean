import K36

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem FlatTop.clearance (F : S.FlatTop v w i j h k g c d') (hz : S.Near z i j) :
    S.Clearance z i j h k := by
  have hh := hz.high h;have hk := hz.high k
  by_cases hc : 1≤c
  · exact Clearance.of_sites (F.one hc) F.edge (by omega) (by omega)
  have hd : 1≤d' := by
    by_contra! hn
    linarith [F.depth hz,
      mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) (show 0≤S.D z h by omega),
      mul_nonpos_of_nonpos_of_nonneg (show d'≤0 by omega) (show 0≤S.D z k by omega)]
  exact Clearance.of_sites (F.swap.one hd).swap F.edge (by omega) (by omega)

namespace Triangle
variable (T : S.Triangle v y₁ y₂ i j g h k 2 c d')
include T

theorem both_unit (hc : 1≤c) : S.Cmp i j h k 1 0 :=
  fun _ _ ht hs e => T.one_cost (by omega) (by omega) (by omega)

theorem common (hz : S.Near z i j) : S.PairedList i j h k ∧ S.Margin z i j h k := by
  have hh := hz.high h;have hk := hz.high k
  constructor
  · intro t s m n he hp
    have hv := T.bound hp
    have hm := hp.nn.2.2.1;have hn := hp.nn.2.2.2
    rcases (show 0<c*m ∨ 0<d'*n by omega) with h₁|h₂
    · have hc := pos_of_mul_pos_left h₁ hm
      exact ⟨1,0,T.both_unit hc,pos_of_mul_pos_right h₁ hc.le,hn⟩
    have hd := pos_of_mul_pos_left h₂ hn
    exact ⟨0,1,(T.swap.both_unit hd).swap,hm,pos_of_mul_pos_right h₂ hd.le⟩
  by_cases hc : 1≤c
  · exact (T.both_unit hc).margin (by omega) (by omega)
  have hd : 1≤d' := by
    by_contra! hn
    have hg := T.depth z;rw [hz.wi,hz.wj] at hg
    linarith [hz.high g,
      mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) (show 0≤S.D z h by omega),
      mul_nonpos_of_nonpos_of_nonneg (show d'≤0 by omega) (show 0≤S.D z k by omega)]
  exact (T.swap.both_unit hd).swap.margin (by omega) (by omega)

end Triangle

end Oda.Concrete.Smooth

