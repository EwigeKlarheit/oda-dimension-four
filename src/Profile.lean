import Sharp
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {ι ξ κ σ X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  {n : ℕ}

/-- For ordinary reciprocal thresholds cap i = 1/Hᵢ, a strict superlevel
has at most i prior independent directions (indices start at zero).
This definition ranges over the whole odd class, not just one list. -/
def Profile (odd : (X →ₗ[ℝ] ℝ) → Prop) (support : (X →ₗ[ℝ] ℝ) → ℝ) (cap : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, finrank ℝ (Submodule.span ℝ {f | odd f ∧ cap k < 1/support f}) ≤ k.val

theorem rank_contained (f : ι → X →ₗ[ℝ] ℝ) (T : Finset ι)
    (V : Submodule ℝ (X →ₗ[ℝ] ℝ)) (h : ∀ i ∈ T, f i ∈ V) :
    rowRank f T ≤ finrank ℝ V := by
  letI : FiniteDimensional ℝ (Module.Dual ℝ V) :=
    Subspace.instModuleDualFiniteDimensional (K:=ℝ) (V:=↥V)
  let g : Module.Dual ℝ V →ₗ[ℝ] (↥T → ℝ) :=
    LinearMap.pi (fun i : T => Module.Dual.eval ℝ V ⟨f i.val,h _ i.property⟩)
  have hle : LinearMap.range (restrictRows f T) ≤ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨V.dualRestrict (Module.Dual.eval ℝ X x),rfl⟩
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le g).trans_eq (Subspace.dual_finrank_eq (K:=ℝ) (V:=↥V)))

/-- Low-score auxiliary rows, including the even constraints of R9 §6,
do not increase the rank-weighted budget. -/
theorem Profile.threshold {odd : (X →ₗ[ℝ] ℝ) → Prop}
    {support : (X →ₗ[ℝ] ℝ) → ℝ} {cap : Fin n → ℝ}
    (h : Profile odd support cap) (hdim : finrank ℝ X ≤ n)
    (f : ι → X →ₗ[ℝ] ℝ) (score : ι → ℝ)
    (hs : ∀ i, (odd (f i) ∧ score i ≤ 1/support (f i)) ∨ (∀ k, score i ≤ cap k)) :
    Threshold f score cap where
  dim T := (LinearMap.finrank_range_le (restrictRows f T)).trans hdim
  witness T k hk := by
    by_contra! hn
    refine (not_le_of_gt hk) ((rank_contained f T _ ?_).trans (h k))
    intro i hi
    rcases hs i with h₁ | h₂
    · exact Submodule.subset_span ⟨h₁.1,(hn i hi).trans_le h₁.2⟩
    · exact (not_le_of_gt (hn i hi) (h₂ k)).elim

namespace Selling.Realization
variable {M : Type*} [AddCommGroup M] {G : Selling.Metric M} {a b c : M}
  (A : Realization G X)

def e4 : M × ℤ →+ X × ℝ := A.e.prodMap (Int.castAddHom ℝ)

omit [FiniteDimensional ℝ X] in
theorem e4_eval (z : M) (k : ℤ) : A.e4 (z,k) = (A.e z,(k:ℝ)) := rfl

include A in
theorem dim (H : Selling.Basis3 a b c) : finrank ℝ (X × ℝ) ≤ 4 := by
  let Y : Fin 3 → X := ![A.e a,A.e b,A.e c]
  let W := Submodule.span ℝ (Set.range Y)
  have hW : W = ⊤ := by
    have hsub : Submodule.span ℝ (Set.range A.e) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨u,v,w,rfl⟩ := H.spans x
      rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
      have hY (i : Fin 3) : Y i ∈ W := Submodule.subset_span (Set.mem_range_self i)
      simp only [← Int.cast_smul_eq_zsmul ℝ]
      exact W.add_mem (W.add_mem (W.smul_mem (u:ℝ) (hY 0)) (W.smul_mem (v:ℝ) (hY 1)))
        (W.smul_mem (w:ℝ) (hY 2))
    exact eq_top_iff.mpr (fun x _ => hsub (A.spans x))
  have h : finrank ℝ W ≤ 3 := by simpa using (finrank_range_le_card (R := ℝ) Y)
  rw [hW,finrank_top] at h
  rw [finrank_prod,finrank_self]
  omega

variable [Fintype ξ] [Fintype κ] {s R : ℝ}
  {u : ξ → Cov X} {v : κ → Cov X} {support : Cov X → ℝ} {cap : Fin 4 → ℝ}

/-- Sharp covering inequality of §8 in adapted lattice coordinates.
The conclusion bounds every polar evaluation with one common w. -/
theorem cover_adapted (H : Selling.Basis3 a b c) (z : M) (y : X)
    (hs : 0 < s) (ho : A.Shortest z y s)
    (hp : ∀ f, A.isOdd z f → 0 < support f)
    (hm : ∀ f, A.isOdd z f → ∀ B : ℝ,
      (∀ x t, (f (x,t))^2 ≤ B * A.cost y s x t) → support f ≤ B)
    (prof : Profile (A.isOdd z) support cap) (hc : ∀ k, 0 ≤ cap k)
    (C : Contacts u v R)
    (hscore : ∀ i, (A.isOdd z (u i) ∧ C.score i ≤ 1/support (u i)) ∨
      (∀ k, C.score i ≤ cap k)) :
    ∃ w : M, ∀ f : Cov X, (∀ x t, (f (x,t))^2 ≤ R^2 * A.cost y s x t) →
      (f (A.e (z + (2:ℤ) • w),1))^2 ≤ (∑ k, cap k)^2 := by
  have hd := A.dim H
  have hh : A.Heights z y s support cap :=
    ⟨hp,hm,fun f hf => prof.threshold hd f _ (fun i => Or.inl ⟨hf i,le_rfl⟩)⟩
  have hR := C.dual (prof.threshold hd u C.score hscore) hc
  obtain ⟨w,hw⟩ := A.sharp z y hh hs ho hc H
  refine ⟨w,?_⟩
  intro f hf
  rw [sq (∑ k, cap k)]
  exact (hf _ _).trans ((mul_le_mul_of_nonneg_left hw (sq_nonneg R)).trans
    (mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg (fun i _ => hc i))))

theorem split_adapted (H : Selling.Basis3 a b c) (z : M) (y : X)
    (hs : 0 < s) (ho : A.Shortest z y s)
    (hp : ∀ f, A.isOdd z f → 0 < support f)
    (hm : ∀ f, A.isOdd z f → ∀ B : ℝ,
      (∀ x t, (f (x,t))^2 ≤ B * A.cost y s x t) → support f ≤ B)
    (prof : Profile (A.isOdd z) support cap) (hc : ∀ k, 0 ≤ cap k)
    (C : Contacts u v R)
    (hscore : ∀ i, (A.isOdd z (u i) ∧ C.score i ≤ 1/support (u i)) ∨
      (∀ k, C.score i ≤ cap k)) (hb : ∑ k, cap k ≤ 1)
    (j : ℤ) (r : σ → Cov X) (h : σ → ℝ)
    (hd : ∀ i, 0 < depth (z,2*j+1) A.e4 r h i)
    (hpolar : ∀ i x t, (r i (x,t))^2 ≤ (depth (z,2*j+1) A.e4 r h i)^2 * (R^2*A.cost y s x t)) :
    ∃ P Q, inside A.e4 r h P ∧ inside A.e4 r h Q ∧ P+Q = (z,2*j+1) := by
  obtain ⟨w,hw⟩ := A.cover_adapted H z y hs ho hp hm prof hc C hscore
  apply pair_of_strip (w := (w,-j)) (fun i => (hd i).le)
  intro i
  have heq : A.e4 ((z, 2*j+1) + (2:ℤ) • (w,-j)) = (A.e (z + (2:ℤ) • w),1) := by
    rw [Prod.smul_mk,Prod.mk_add_mk,A.e4_eval]
    simp
  rw [heq]
  let δ := depth (z,2*j+1) A.e4 r h i
  have hd' : 0 < δ^2 := sq_pos_of_pos (hd i)
  have e (x : X × ℝ) : ((δ⁻¹ • r i) x)^2 = (r i x)^2 / δ^2 := by
    rw [LinearMap.smul_apply,smul_eq_mul,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
  have hj := hw (δ⁻¹ • r i) (fun x t => by
    rw [e]
    exact (div_le_iff₀ hd').mpr ((hpolar i x t).trans_eq (mul_comm _ _)))
  rw [e] at hj
  have hc0 := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hc k)
  have hs' : (∑ k, cap k)^2 ≤ 1 := by nlinarith
  simpa only [one_mul] using (div_le_iff₀ hd').mp (hj.trans hs')

end Selling.Realization
end Oda.Parity
