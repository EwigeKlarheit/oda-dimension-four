import Adapt

/-! Sharp rank-four transference on an arbitrary lattice basis. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling.Realization

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {G : Metric M} (A : Realization G X) (z : M)

/-- An odd integral functional on the original lattice. -/
def oddOn (u : X →ₗ[ℝ] ℝ) : Prop :=
  ∃ f : M →+ ℤ, (∃ k : ℤ, f z = 2*k+1) ∧ u = A.ext f

variable {A z} {support : (X →ₗ[ℝ] ℝ) → ℝ} {cap : Fin 4 → ℝ}

namespace Adapted
variable (D : A.Adapted z)

theorem odd_push (f : Cov D.K) (hf : D.small.isOdd (D.coord z) f) :
    A.oddOn z (D.push f) := by
  obtain ⟨u,q,ho,rfl⟩ := hf
  exact ⟨D.integerRow u q,D.integer_odd u q ho,D.row_eq u q⟩

theorem rank_push {ι : Type*} (f : ι → Cov D.K) (T : Finset ι) :
    rowRank f T ≤ rowRank (fun i => D.push (f i)) T := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨D.pack x, by
    ext i
    change f i.val (D.coordinates (D.pack x)) = f i.val x
    rw [D.inv_pack]⟩

theorem coset (w : K3) :
    ∃ m : M, A.e (z+(2:ℤ) • m) = D.pack (D.small.e (D.coord z+(2:ℤ) • w),1) := by
  obtain ⟨j,hj⟩ := D.least.odd
  refine ⟨D.b (w,-j),?_⟩
  have he : z + (2:ℤ) • D.b (w,-j) = D.b (D.coord z+(2:ℤ) • w,1) := by
    apply D.b.symm.injective
    rw [map_add,map_zsmul,D.b.symm_apply_apply,D.b.symm_apply_apply]
    apply Prod.ext
    · rfl
    · rw [D.snd_eq] at hj
      change (D.b.symm z).2 + (2:ℤ) • (-j) = 1
      simp; omega
  rw [he,← D.pack_inv (A.e _),D.coordinates_eq,D.coord_eq,D.b.symm_apply_apply,
    D.hb,Int.cast_one]

variable [FiniteDimensional ℝ X]

include D in
theorem rank_bound : finrank ℝ X ≤ 4 := by
  rw [D.iso.finrank_eq]
  exact D.small.dim standard3

theorem heights
    (hp : ∀ f, A.oddOn z f → 0 < support f)
    (hm : ∀ f, A.oddOn z f → ∀ B : ℝ,
      (∀ x, (f x)^2 ≤ B * A.form x x) → support f ≤ B)
    (prof : Profile (A.oddOn z) support cap) :
    D.small.Heights (D.coord z) D.y D.s (fun u => support (D.push u)) cap where
  positive f hf := hp _ (D.odd_push f hf)
  lower f hf B hB := by
    apply hm _ (D.odd_push f hf) B
    intro x
    obtain ⟨⟨x,t⟩,rfl⟩ := (show Function.Surjective D.pack from fun x =>
      ⟨D.coordinates x,D.pack_inv x⟩) x
    rw [D.push_eq,← D.cost_eq]
    exact hB x t
  profile f hf := by
    have ht := prof.threshold D.rank_bound (fun i => D.push (f i))
      (fun i => 1/support (D.push (f i))) (fun i => Or.inl ⟨D.odd_push _ (hf i),le_rfl⟩)
    exact ⟨fun T => (D.rank_push f T).trans (ht.dim T),fun T k h =>
      ht.witness T k (h.trans_le (D.rank_push f T))⟩

end Adapted

theorem odd_exists (B : K4 ≃+ M) (hz : ¬∃ m : M, z = (2:ℤ) • m) :
    ∃ p : M →+ ℤ, ∃ k : ℤ, p z = 2*k+1 := by
  by_contra! hn
  let x := B.symm z
  let m : K4 := (fun i => x.1 i / 2,x.2/2)
  apply hz
  refine ⟨B m, ?_⟩
  apply B.symm.injective
  rw [map_zsmul,B.symm_apply_apply]
  ext i
  · let f : M →+ ℤ := {
      toFun := fun a => (B.symm a).1 i
      map_zero' := by simp
      map_add' := by simp
    }
    have he : x.1 i ≠ 2*(x.1 i/2)+1 := hn f _
    change x.1 i = (2:ℤ) • (x.1 i/2)
    simp; omega
  · let g : M →+ ℤ := (AddMonoidHom.snd K3 ℤ).comp B.symm.toAddMonoidHom
    have he : x.2 ≠ 2*(x.2/2)+1 := hn g _
    change x.2 = (2:ℤ) • (x.2/2)
    simp; omega

variable [FiniteDimensional ℝ X]
  {ι κ σ : Type*} [Fintype ι] [Fintype κ]
  {u : ι → X →ₗ[ℝ] ℝ} {v : κ → X →ₗ[ℝ] ℝ} {R : ℝ}

/-- Rank-four primal transference, on an arbitrary basis. No adapted
chart, minimizing row or reduced kernel basis is given as input. -/
theorem sharp_lattice (h : A.Definite) (B : K4 ≃+ M)
    (hz : ¬∃ m : M, z = (2:ℤ) • m)
    (hp : ∀ f, A.oddOn z f → 0 < support f)
    (hm : ∀ f, A.oddOn z f → ∀ L : ℝ,
      (∀ x, (f x)^2 ≤ L * A.form x x) → support f ≤ L)
    (prof : Profile (A.oddOn z) support cap) (hc : ∀ k, 0 ≤ cap k) :
    finrank ℝ X ≤ 4 ∧
    ∃ w : M, A.form (A.e (z+(2:ℤ) • w)) (A.e (z+(2:ℤ) • w)) ≤ ∑ k, cap k := by
  obtain ⟨D⟩ := adapted_exists h B (odd_exists B hz)
  obtain ⟨w,hw⟩ := D.small.sharp _ _ (D.heights hp hm prof) D.least.pos D.shortest hc standard3
  obtain ⟨m,hm⟩ := D.coset w
  exact ⟨D.rank_bound,m,by rw [hm,← D.cost_eq]; exact hw⟩

/-- The lattice-vector part and the contact bound have exactly the
same reciprocal threshold budget. -/
theorem sharp_cover (h : A.Definite) (B : K4 ≃+ M)
    (hz : ¬∃ m : M, z = (2:ℤ) • m)
    (hp : ∀ f, A.oddOn z f → 0 < support f)
    (hm : ∀ f, A.oddOn z f → ∀ L : ℝ,
      (∀ x, (f x)^2 ≤ L * A.form x x) → support f ≤ L)
    (prof : Profile (A.oddOn z) support cap) (hc : ∀ k, 0 ≤ cap k)
    (C : Contacts u v R)
    (hscore : ∀ i, (A.oddOn z (u i) ∧ C.score i ≤ 1/support (u i)) ∨
      (∀ k, C.score i ≤ cap k)) :
    ∃ w : M, ∀ f : X →ₗ[ℝ] ℝ, (∀ x, (f x)^2 ≤ R^2 * A.form x x) →
      (f (A.e (z+(2:ℤ) • w)))^2 ≤ (∑ k, cap k)^2 := by
  obtain ⟨hd,w,hw⟩ := sharp_lattice h B hz hp hm prof hc
  have hR := C.dual (prof.threshold hd u C.score hscore) hc
  refine ⟨w,fun f hf => ?_⟩
  rw [sq (∑ k, cap k)]
  exact (hf _).trans ((mul_le_mul_of_nonneg_left hw (sq_nonneg R)).trans
    (mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg (fun i _ => hc i))))

/-- Return an actual integral pair satisfying all original inequalities. -/
theorem sharp_split (h : A.Definite) (B : K4 ≃+ M)
    (hz : ¬∃ m : M, z = (2:ℤ) • m)
    (hp : ∀ f, A.oddOn z f → 0 < support f)
    (hm : ∀ f, A.oddOn z f → ∀ L : ℝ,
      (∀ x, (f x)^2 ≤ L * A.form x x) → support f ≤ L)
    (prof : Profile (A.oddOn z) support cap) (hc : ∀ k, 0 ≤ cap k)
    (C : Contacts u v R)
    (hscore : ∀ i, (A.oddOn z (u i) ∧ C.score i ≤ 1/support (u i)) ∨
      (∀ k, C.score i ≤ cap k)) (hb : ∑ k, cap k ≤ 1)
    (r : σ → X →ₗ[ℝ] ℝ) (b : σ → ℝ)
    (hd : ∀ i, 0 < depth z A.e r b i)
    (hpolar : ∀ i x, (r i x)^2 ≤ (depth z A.e r b i)^2 * (R^2*A.form x x)) :
    ∃ P Q, inside A.e r b P ∧ inside A.e r b Q ∧ P+Q = z := by
  obtain ⟨w,hw⟩ := sharp_cover h B hz hp hm prof hc C hscore
  apply pair_of_strip (w := w) (fun i => (hd i).le)
  intro i
  let δ := depth z A.e r b i
  have hd' : 0 < δ^2 := sq_pos_of_pos (hd i)
  have e (x : X) : ((δ⁻¹ • r i) x)^2 = (r i x)^2 / δ^2 := by
    rw [LinearMap.smul_apply,smul_eq_mul,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
  have hj := hw (δ⁻¹ • r i) (fun x => by
    rw [e]
    exact (div_le_iff₀ hd').mpr ((hpolar i x).trans_eq (mul_comm _ _)))
  rw [e] at hj
  have hc0 := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hc k)
  have hs' : (∑ k, cap k)^2 ≤ 1 := by nlinarith
  simpa only [one_mul] using (div_le_iff₀ hd').mp (hj.trans hs')

end Oda.Parity.Selling.Realization
