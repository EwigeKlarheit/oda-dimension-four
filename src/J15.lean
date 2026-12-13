import J14

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

theorem Side.cover (A : S.Side z u p) (B : S.Side z u (-p)) (hd : ∀ i, 3 ≤ S.D z i)
    (hp : S.foreignRow z p) (hq : S.foreignRow z (-p)) (hn : ¬S.correction z) :
    A.loss+B.loss ≤ 4 * value (S.D z) u := by
  rcases le_or_gt A.loss (2 * value (S.D z) u) with h|h
  · rcases le_or_gt B.loss (2 * value (S.D z) u) with h'|h'
    · linarith
    have H := B.together hd hq hn
    rw [neg_neg] at H;rw [add_comm];exact H A hp h'
  exact A.together hd hp hn B hq h

variable [Nonempty V]

theorem gap_endpoint (hd : ∀ i, 3 ≤ S.D z i) (ho : ∃ k, p z = 2*k+1)
    (hp : S.foreignRow z p) (hq : S.foreignRow z (-p)) (hn : ¬S.correction z)
    (f : R4 →ₗ[ℝ] ℝ) :
    9/2 ≤ width (Y (V:=V) z) f + width (Y (V:=V) z) (f+extend p) := by
  let g := extend p
  obtain ⟨q,hq',hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (cont_line (Y (V:=V) z) f g).continuousOn
  have hm : ∀ t ∈ Set.Icc (0:ℝ) 1, width (Y (V:=V) z) (f+q • g) ≤
      width (Y (V:=V) z) (f+t • g) := fun _ ht => hmin ht
  have hr : tilted (V:=V) z (f+q • g) p (1-q) 0 0 := by
    refine ⟨⟨le_rfl,sub_nonneg.mpr hq'.2⟩,?_⟩
    intro t ht
    change width _ (_+ (0:ℝ) • g) - _ ≤ width _ (_+t • g) - _
    simp only [zero_smul,add_zero,add_assoc,← add_smul,zero_mul,sub_zero]
    exact hm (q+t) ⟨by linarith [ht.1,hq'.1],by linarith [ht.2]⟩
  have hl : tilted (V:=V) z (f+q • g) (-p) q 0 0 := by
    refine ⟨⟨le_rfl,hq'.1⟩,?_⟩
    intro t ht
    unfold linecost
    rw [map_neg,zero_smul,add_zero,smul_neg,add_assoc,← sub_eq_add_neg,← sub_smul q t g,
      zero_mul,zero_mul,sub_zero,sub_zero]
    exact hm (q-t) ⟨by linarith [ht.2],by linarith [ht.1,hq'.2]⟩
  obtain ⟨A,hA⟩ := S.side ho hr
  have ho' : ∃ k, (-p) z = 2*k+1 := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨-k-1,by rw [AddMonoidHom.neg_apply,hk];ring⟩
  obtain ⟨B,hB⟩ := S.side ho' hl
  unfold linecost at hA hB
  unfold g at hA hB
  rw [add_assoc,← add_smul,add_sub_cancel,one_smul] at hA
  rw [map_neg,smul_neg,add_neg_cancel_right] at hB
  unfold g at A B
  linarith [A.cover B hd hp hq hn]

end Oda.Concrete.Smooth

