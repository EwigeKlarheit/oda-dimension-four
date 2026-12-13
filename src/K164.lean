import K163

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Tight
variable (A:S.Tight z i j h m x)
include A

theorem same_min (M:S.Board v i j h k) (C:S.PairedList i j h k) :
    m=S.sl h x ∧ ∃q,S.Pos i j h k 2 1 m q ∧ S.sl k x<q := by
  obtain ⟨a,b,U,ha,_⟩:=C (by decide) (pos_of_plank h k A.real)
  have hl:=A.low_y (U (t:=2) (s:=1) (by decide) (by decide) (by decide))
  obtain ⟨u,d,P,Q,hu⟩:=M.reach_min A
  obtain ⟨a',b',W,ha',hb'⟩:=C (by decide) P
  have hf := (A.fixed (W (t:=1) (s:=2) (by decide) (by decide) (by decide)) (by omega))
  exact ⟨by omega,d,Q,by omega⟩

theorem matched (M:S.Board v i j h k) (C:S.PairedList i j h k) :
    m=S.sl h x ∧ S.Pos i j h k 2 1 (S.sl h x) (S.sl k x+1) := by
  obtain ⟨hm,q,Q,hq⟩:=A.same_min M C
  obtain ⟨a,b,U,ha,hb⟩:=C (by decide) (pos_of_plank h k A.real)
  obtain ⟨ha',hb'⟩ := A.fixed (U (t:=1) (s:=2) (by decide) (by decide) (by decide)) ha
  refine ⟨hm,?_⟩
  have P:=U (t:=2) (s:=1) (by decide) (by decide) (by decide)
  rw [←ha',←hb'] at P;rw [hm] at Q
  exact (M.swap.along_h P.swap Q.swap (by omega) (by omega)).swap

theorem flat_step (hk:S.sl k x=0) (P:S.Pos i j h k 1 2 (S.sl h x+1) 0) :
    S.Stroll i j h k x := by
  apply A.step P rfl
  intro p q P _
  rw [hk,sub_self,mul_zero]
  have := P.nn;omega

end Tight

end Oda.Concrete.Smooth

