import J49

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

theorem board (hi : S.level i v = 0) (hj : S.level j v = 0) :
    ∃ h k, S.Board v i j h k := by
  classical
  have hh : (extra S i (duo j l) v).card=2 := by
    have := T.lab.extra_count hi
    rw [show (duo j l).card=2 by simp [duo,T.jl]] at this; omega
  obtain ⟨a,c,hac,he⟩ := Finset.card_eq_two.mp hh
  obtain ⟨ha,hai,haj⟩ := extra_iff.mp (show a ∈ extra S i (duo j l) v by simp [he])
  obtain ⟨hc,hci,hcj⟩ := extra_iff.mp (show c ∈ extra S i (duo j l) v by simp [he])
  simp [duo] at haj hcj
  exact ⟨a,c,hi,hj,ha,hc,T.ij,hai.symm,hci.symm,Ne.symm haj.1,Ne.symm hcj.1,hac⟩

include M

omit [Fintype I] in
theorem hl : h ≠ l := fun e => by
  have := T.rem M.i0 M.j0
  have := e ▸ M.h0
  omega

theorem across : ∃ w : V, S.Board w i l h k := by
  classical
  obtain ⟨w,hi,hj,he⟩ := T.lab.change_label M.i0 (j:=j) (by simp [duo])
  have hf := T.add w
  rw [show S.sl i w=0 from hi,show S.sl j w=1 from hj,mul_zero] at hf
  have ha : h ∈ extra S i (duo j l) w := by
    rw [he,extra_iff]
    exact ⟨M.h0,M.ih.symm,by simp [duo,T.hl M,M.jh.symm]⟩
  have hc : k ∈ extra S i (duo j l) w := by
    rw [he,extra_iff]
    exact ⟨M.k0,M.ik.symm,by simp [duo,T.hl M.swap,M.jk.symm]⟩
  exact ⟨w,hi,show S.sl l w=0 by omega,(extra_iff.mp ha).1,(extra_iff.mp hc).1,
    T.il,M.ih,M.ik,(T.hl M).symm,(T.hl M.swap).symm,M.hk⟩

end Twin

end Oda.Concrete.Smooth

