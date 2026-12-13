import J87

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Twin
variable (T : S.Twin z i j l 1) (M : S.Board v i j h k)
include T

omit [Fintype I] in
theorem thin_depth : S.D z i=4 ∧ S.D z j=3 ∧ S.D z l=3 := by
  have := T.total;have := T.hd j;have := T.hd l;have := T.lab.small;omega

include M

theorem corner_min (hn : ¬ ∃ x ∈ S.plank i j 2 0, S.sl h x=bump S i h 2) :
    bump S i h 2=0 ∧ S.bandFee i h k 2=0 := by
  obtain ⟨x,hx,hi,hj,hh,_,he⟩ := T.at_end M (t:=2) (.inr rfl)
  have ha : S.bandFee i h k 2≠1 := fun e => hn ⟨x,⟨hx,hi,he e⟩,hh⟩
  have := S.fee_bound i h k 2;have := S.bump_fee i h k 2
  have := (bump_bound (S:=S) (t:=2) i h).1;omega

theorem corner_pair (hn : ¬ ∃ x ∈ S.plank i j 2 0, S.sl h x=bump S i h 2) {r : ℤ}
    (hr : r=1 ∨ r=2) :
    ∃ x ∈ S.plank i j 2 r, S.sl h x=0 ∧ S.sl k x=0 := by
  obtain ⟨ha,he⟩ := T.corner_min M hn
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := T.choice M (t:=2) (r:=r) (.inr rfl) (by omega) (by omega)
  exact ⟨x,⟨hx,hi,hj⟩,hh.trans ha,by omega⟩

theorem outer_unit (hns : ¬Split V z)
    (hn : ¬ ∃ x ∈ S.plank i j 2 0, S.sl h x=bump S i h 2) :
    S.unitAt i j 2 0 h k := by
  have hd := T.thin_depth
  have hb := (T.corner_min M hn).1
  rcases M.either_lift T.hd hd.1 hd.2.1 hns with hh|hh
  · obtain ⟨x,hx,h₁,h₂⟩ := M.lift_two hh
    have := (S.sl_iff _).mp hx.1 h
    have he : S.sl h x ≠ bump S i h 2 := fun e => hn ⟨x,hx,e⟩
    exact ⟨x,hx,by omega,h₂⟩
  obtain ⟨x,hx,_,he⟩ := M.swap.lift_two hh
  exact (hn ⟨x,hx,he.trans hb.symm⟩).elim

end Twin

end Oda.Concrete.Smooth

