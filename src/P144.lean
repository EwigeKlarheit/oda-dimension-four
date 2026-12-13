import P143

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
namespace Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b c d t' : ℤ} {n n' : L4 →+ ℤ}

variable [Fintype α] (A : S.Team z i B N T X) (R : S.Outside z i)
  (L : Pane X n t) (U : Pane X (-n) (-(t+1)))
include A R

def labels (L : Pane X n t) (U : Pane X (-n) (-(t+1))) : Fin 8 → α :=
  ![L.a,L.b,L.c,L.d,U.a,U.b,U.c,U.d]

theorem labels_inj (D : Double X n t) : Function.Injective (labels L U) := by
  refine ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨?_,by rw [Fintype.card_fin,A.card R]⟩).1
  intro x
  rcases D.bound x with h|h
  · rcases (L.block.all _).mp h with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  have g : (-n) (X x)= -(t+1) := by rw [AddMonoidHom.neg_apply,h]
  rcases (U.block.all _).mp g with rfl|rfl|rfl|rfl
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  exact ⟨7,rfl⟩

theorem from_positive (D : Double X n t) (M : marked B L)
    (G : Base L U a b c d) (V : Basis a b c d) : False := by
  have h₀ := U.block.one
  simp only [AddMonoidHom.neg_apply,neg_inj] at h₀
  obtain ⟨u,v,J⟩ := A.basis (A.card R) L h₀
  have h : X U.a=X L.a+(X U.a-X L.a) := by abel
  have l : X U.b=X U.a+a • L.e+b • L.f := by
    rw [add_assoc,←G.left,Pane.e];abel
  have r : X U.c=X U.a+c • L.e+d • L.f := by
    rw [add_assoc,←G.right,Pane.f];abel
  have F : Diagonal S i B X (B L.a) (X L.a) L.e L.f (X U.a-X L.a) n u v a b c d :=
    ⟨J,V,labels L U,labels_inj A R L U D,rfl,
      by change X L.b=X L.a+L.e;rw [Pane.e];abel,
      by change X L.c=X L.a+L.f;rw [Pane.f];abel,L.d_eq,h,
      by change X U.b=_;rw [←h,l],
      by change X U.c=_;rw [←h,r],
      by change X U.d=_;rw [←h,U.d_eq,G.left,G.right];abel,
      rfl,M.1.symm,M.2.1,M.2.2⟩
  exact F.impossible A R

end Normalize
end LastForty

end Oda.Concrete.Smooth
