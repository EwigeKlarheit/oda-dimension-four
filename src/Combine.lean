import Bridge

/-! Two opposite runs of slope one share a single budget. A deficit
on one side forces the strong crossing estimate on the other side. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Unique
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  {S : Smooth V I} {j : I} {z : L4} {u : R4 →ₗ[ℝ] ℝ} {p : L4 →+ ℤ}
  {a b E x y : ℝ} {v : V} (H : S.Unique z j)
include H

theorem compensation (hx : 0 < x) (hy : 0 < y) (hd : E < 2*x)
    (hv : S.level j v = 1) (hp : extend p (Y z v) = 1)
    (Q : S.Quote z v (u + a • S.normal j) E)
    (T : S.Quote z v (u + x • extend p + b • S.normal j) (E+x))
    (hr : S.Ride z j u (-p) E y) : 3*y ≤ E := by
  obtain ⟨c,_,d,h₀,h₁,_,ht⟩ := hr
  rw [map_neg,LinearMap.neg_apply,neg_eq_iff_eq_neg] at h₁
  obtain ⟨i,l,hi,hl,hs,hu,hu'⟩ := H.expose hx hd hv hp Q T c h₀ h₁
  obtain ⟨t,ht₀,he⟩ := S.descend v hv i hi
  obtain ⟨hl₀,hp'⟩ := S.pivot v t hv ht₀ i l hi hl he
  have hl₁ := S.live v _ _ hl.ne'
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists t l hl₀
  obtain ⟨s,m,hm,hs'⟩ := S.edge_exists v l hl₁
  have hne : l ≠ j := by
    rintro rfl
    have h := (S.level_zero l v).mpr hl₁
    omega
  have hbase := S.base_edge ht₀ hl₀ hne hw
  have habove := S.above_edge hv hl hm hs'
  let q := embed (S.step t l)
  let U := u + a • S.normal j
  have hq : U q = 0 := by
    unfold q
    rw [hp',map_add,map_smul,show U (embed (S.step v l)) = 0 from hu,
      show U (embed (S.step v i)) = 0 from hu',smul_zero,add_zero]
  have hn : S.normal j q = 0 := S.off_step _ _ _ ((S.level_zero _ _).mp ht₀) hne.symm
  have hn' : S.normal j (Y z v) = 0 := by rw [H.level_eval,hv]; norm_num
  have ha : extend p q ≤ -1 := by
    have h : (1:ℝ) ≤ (S.speed v p l:ℝ) +
        (S.speed v (S.row j) l:ℝ)*(S.speed v p i:ℝ) := by exact_mod_cast hs
    rw [S.speed_eval v p,S.speed_eval v p] at h
    unfold q
    rw [hp',map_add,map_smul,smul_eq_mul]
    linarith
  have hc : E ≤ U (Y z v) + 2*U q := by rw [hq,show U (Y z v) = E from Q.hit]; linarith
  have hc' : E+y ≤ (u + y • extend (-p) + d • S.normal j) (Y z v)
      + 2*(u + y • extend (-p) + d • S.normal j) q := by
    have hm' := Q.hit
    simp only [U,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hn,hn',map_neg,
      LinearMap.neg_apply,hp] at hq hm' ⊢
    nlinarith
  obtain ⟨Q₀,e₀⟩ := S.bridge he hl hp' hm hs' hk hw Q.top hc
  obtain ⟨T₀,e₁⟩ := S.bridge he hl hp' hm hs' hk hw ht hc'
  exact H.cross hy hbase Q₀ T₀ (Q₀.flat e₀ j habove) (T₀.flat e₁ j habove)

theorem basic (hx : 0 < x) (hr : S.Ride z j u p E x) : 3*x ≤ 2*E := by
  rcases H.ride_cases hx hr with h|⟨v,a,b,hv,hp,Q,T⟩
  · linarith
  exact H.middle_payment hx hv hp Q T

theorem deficient (hx : 0 < x) (hr : S.Ride z j u p E x)
    (hy : 0 < y) (hl : S.Ride z j u (-p) E y) (hd : E < 2*x) : x+y ≤ E := by
  rcases H.ride_cases hx hr with h|⟨v,a,b,hv,hp,Q,T⟩
  · linarith
  linarith [H.middle_payment hx hv hp Q T,H.compensation hx hy hd hv hp Q T hl]

theorem paired (hn : 0 ≤ E)
    (hr : x = 0 ∨ 0 < x ∧ S.Ride z j u p E x)
    (hl : y = 0 ∨ 0 < y ∧ S.Ride z j u (-p) E y) : x+y ≤ E := by
  rcases hr with rfl|⟨hx,hr⟩
  · rcases hl with rfl|⟨hy,hl⟩
    · linarith
    linarith [H.basic hy hl]
  rcases hl with rfl|⟨hy,hl⟩
  · linarith [H.basic hx hr]
  rcases lt_or_ge E (2*x) with h|h
  · exact H.deficient hx hr hy hl h
  rcases lt_or_ge E (2*y) with h'|h'
  · rw [add_comm]
    exact H.deficient hy hl hx (by rwa [neg_neg]) h'
  linarith

end Oda.Concrete.Smooth.Unique
