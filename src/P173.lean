import P172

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
  {R : Pane X n t} {U : Pane X n' t'}

theorem marked.turn (M : marked B R) : marked B (Normalize.turn R) := by
  change B R.b=B R.c ∧ B R.a=(!B R.b) ∧ B R.d=(!B R.b)
  rw [M.2.2,M.2.1,Bool.not_not,M.1]
  exact ⟨rfl,rfl,rfl⟩

variable [Fintype α] (A : S.Team z i B N T X) (Z : S.Outside z i)
  (L : Pane X n t) (W : Pane X (-n) (-(t+1)))
include A Z

theorem parallel (e : W.e=L.e) :
    ∃ W' : Pane X (-n) (-(t+1)), ∃ m : ℤ, W'.e=L.e ∧ W'.f=m • L.e+L.f := by
  obtain ⟨a,b,c,d,G⟩ := plane_basis A Z L W
  have h₀ := W.block.one
  rw [AddMonoidHom.neg_apply,neg_inj] at h₀
  obtain ⟨u,v,T⟩ := A.basis (A.card Z) L h₀
  have l := congrArg u (e.symm.trans G.left)
  have r := congrArg v (e.symm.trans G.left)
  simp only [map_add,map_zsmul,T.ue,T.uf,T.we,T.wf,smul_zero,add_zero,zero_add] at l r
  simp only [zsmul_eq_mul,Int.cast_id,mul_one] at l r
  have k := G.det
  rw [←l,←r,zero_mul,one_mul,sub_zero] at k
  rcases k with h|h
  · exact ⟨W,c,e,by rw [G.right,h,one_smul]⟩
  exact ⟨across W,-c,(across_e W).trans e,
    by rw [across_f,G.right,h,neg_smul,neg_smul,one_smul];abel⟩

theorem orient_shared (e : W.e=L.e) (M : marked B L)
    (neq : ∀P : Pane X n t,∀Q : Pane X (-n) (-(t+1)),Q.e≠P.e ∨ Q.f≠P.f) :
    ∃ L' : Pane X n t, ∃W' : Pane X (-n) (-(t+1)), ∃ m : ℤ,
      marked B L' ∧ 1≤m ∧ W'.e=L'.e ∧ W'.f=m • L'.e+L'.f := by
  obtain ⟨W',m,he,hf⟩ := parallel A Z L W e
  have hm : m≠0 := by
    intro h
    rw [h,zero_smul,zero_add] at hf
    exact (neq L W').elim (fun h=>h he) (fun h=>h hf)
  rcases lt_or_gt_of_ne hm with lt|gt
  · exact ⟨turn L,turn W',-m,M.turn,by omega,by rw [turn_e,turn_e,he],
      by rw [turn_f,turn_e,turn_f,neg_smul,smul_neg,neg_neg,hf]⟩
  exact ⟨L,W',m,M,gt,he,hf⟩

end Normalize
end LastForty

end Oda.Concrete.Smooth
