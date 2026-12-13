import K103

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace FlatTop
variable (F:S.FlatTop v w i j h k g c d')
include F

theorem at_y : S.NewRay z i j h k := by
  intro p q m hp hq A
  exact False.elim (A.forbid F.base hp hq F.edge (fun t s P=>P.nn.2.2))

theorem force_x {p q:ℤ} (hz:S.Near z i j) (hp:0<p) (hq:0<q)
    (A:S.Ask z j i h k p q m) : 1≤c := by
  by_contra! hc
  have hd : 1≤d' := by
    by_contra! hd
    have := hz.high h;have := hz.high k
    linarith [F.depth hz,mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega)
      (show 0≤S.D z h by omega),mul_nonpos_of_nonpos_of_nonneg (show d'≤0 by omega)
      (show 0≤S.D z k by omega)]
  apply A.forbid F.base.switch hp hq (F.swap.one hd).swap.switch
  intro x y P
  have := mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) P.nn.2.2.1
  have := F.lower P.switch
  exact ⟨P.nn.2.2.1,pos_of_mul_pos_right (show 0<d'*y by omega) (by omega)⟩

theorem from_x (hz:S.Near z i j) (H:S.LevelShelf z) : S.NewRay z j i h k := by
  intro p q m hp hq A
  have hc := F.force_x hz hp hq A
  have hd := F.swap.force_x hz hq hp A.swap
  exact A.from_units F.base.switch hp hq hz.switch (F.one hc).switch
    (F.swap.one hd).swap.switch (H hz F hc hd)

end FlatTop

theorem Board.inserted (M:S.Board v i j h k) (hz:S.Near z i j)
    (H:S.LevelCorner z) (G:S.LevelShelf z) : S.NewRay z i j h k := by
  cases M.portrait hz with
  | common C _ => exact fun _ _ _ hp hq A=>A.share M hz hp hq C
  | flat _ _ _ _ F => exact F.at_y
  | revflat _ _ _ _ F => exact F.from_x hz.switch G
  | tilt _ _ _ _ _ _ _ _ B => exact B.at_y hz H
  | flip _ _ _ _ _ _ _ _ B => exact B.from_x hz.switch H

end Oda.Concrete.Smooth

