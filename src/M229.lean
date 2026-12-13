import M228

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}

structure Fence (N:α→L4→+ℤ) {X:α→L4} {n:L4→+ℤ} {t:ℤ} (P:Pane X n t) (D Y F:ℤ):Prop where
  left:N P.c P.e*F+N P.c P.f*(Y-D)<0
  right:N P.d P.e*(F-D)+N P.d P.f*(Y-D)<0

omit [Fintype I] in
theorem Team.side (A:S.Team z i B N T X) (P:Pane X n t):
    N P.c P.e<0 ∧ 0<N P.c P.f ∧ 0<N P.d P.e ∧ 0<N P.d P.f:=by
  have h₁:=congrArg (N P.c) P.corner
  have h₂:=congrArg (N P.d) P.corner
  rw[map_add,map_add] at h₁ h₂
  have :=A.below P.block.cd.symm;have :=A.below P.block.ac;have :=A.below P.block.cd
  have :=A.below P.block.bd
  simp only[Pane.e,Pane.f,map_sub];omega

omit [Fintype I] in
theorem Fence.middle {D Y F:ℤ} (H:Fence N P D Y F) (A:S.Team z i B N T X)
    (he:D≤Y) :0<F ∧ F<D:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=A.side P
  constructor
  · by_contra! hn
    exact H.left.not_ge (add_nonneg (mul_nonneg_of_nonpos_of_nonpos h₁.le hn)
      (mul_nonneg h₂.le (sub_nonneg.mpr he)))
  by_contra! hn
  exact H.right.not_ge (add_nonneg (mul_nonneg h₃.le (sub_nonneg.mpr hn))
    (mul_nonneg h₄.le (sub_nonneg.mpr he)))

end Oda.Concrete.Smooth

