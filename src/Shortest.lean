import Primitive

/-! Real dual minimization and the perpendicular foot. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling.Realization

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {G : Metric M} (A : Realization G X)

theorem symmetric (x y : X) : A.form x y = A.form y x := by
  refine Submodule.span_induction₂
    (p := fun u v _ _ => A.form u v = A.form v u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (A.spans x) (A.spans y)
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    rw [A.agrees,A.agrees,G.symm]
  · intro _ _; simp
  · intro _ _; simp
  · intro a b c _ _ _ ha hb; simp [ha,hb]
  · intro a b c _ _ _ ha hb; simp [ha,hb]
  · intro t a b _ _ ha; simp [ha]
  · intro t a b _ _ ha; simp [ha]

def Definite : Prop := ∀ x : X, x ≠ 0 → 0 < A.form x x

theorem nonneg_real (h : A.Definite) (x : X) : 0 ≤ A.form x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h x hx).le

theorem cauchy (h : A.Definite) (x y : X) :
    (A.form x y)^2 ≤ A.form x x * A.form y y := by
  by_cases hx : x = 0
  · simp [hx]
  have ha := h x hx
  have hq := A.nonneg_real h (A.form x x • y - A.form x y • x)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,A.symmetric y x] at hq
  apply le_of_mul_le_mul_left _ ha
  linarith

variable [FiniteDimensional ℝ X]

theorem onto (h : A.Definite) : Function.Surjective A.form := by
  letI : FiniteDimensional ℝ (X →ₗ[ℝ] ℝ) :=
    Subspace.instModuleDualFiniteDimensional (K:=ℝ) (V:=X)
  have hinj : Function.Injective A.form := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    change A.form x = 0 at hx
    change x = 0
    by_contra hn
    exact (h x hn).ne' (by rw [hx]; rfl)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hinj]
  exact (Subspace.dual_finrank_eq (K:=ℝ) (V:=X)).symm

def riesz (h : A.Definite) (p : M →+ ℤ) : X :=
  (A.onto h (A.ext p)).choose

theorem riesz_eq (h : A.Definite) (p : M →+ ℤ) : A.form (A.riesz h p) = A.ext p :=
  (A.onto h (A.ext p)).choose_spec

def normSq (h : A.Definite) (p : M →+ ℤ) : ℝ :=
  A.form (A.riesz h p) (A.riesz h p)

theorem upper (h : A.Definite) (p : M →+ ℤ) (x : X) :
    (A.ext p x)^2 ≤ A.normSq h p*A.form x x := by
  rw [← A.riesz_eq h p]
  exact A.cauchy h _ _

theorem bound_sharp (h : A.Definite) (p : M →+ ℤ)
    (z : M) (hz : ∃ k : ℤ, p z = 2*k+1) :
    0 < A.normSq h p ∧
    ∀ B : ℝ, (∀ x, (A.ext p x)^2 ≤ B*A.form x x) → A.normSq h p ≤ B := by
  obtain ⟨k,hk⟩ := hz
  have hp : 0 < A.normSq h p := by
    apply h
    intro he
    have he' := A.row p z
    rw [← A.riesz_eq h p,he,map_zero,LinearMap.zero_apply] at he'
    have hn : p z ≠ 0 := by omega
    exact hn (by exact_mod_cast he'.symm)
  refine ⟨hp,fun B hB => ?_⟩
  have hr := hB (A.riesz h p)
  rw [← A.riesz_eq h p, sq] at hr
  exact le_of_mul_le_mul_right hr hp

theorem foot (h : A.Definite) {z : M} {p : M →+ ℤ} {s : ℝ}
    (hp : A.LeastRow z p s) :
    ∃ o : X, A.ext p o = 1 ∧ ∀ x, A.form o x = A.ext p x / s := by
  have heq := le_antisymm
    ((A.bound_sharp h p z hp.odd).2 s hp.upper)
    (hp.minimal p hp.odd _ (A.upper h p))
  refine ⟨s⁻¹ • (A.riesz h p),?_,fun x => ?_⟩
  · rw [map_smul,smul_eq_mul,← A.riesz_eq h p]
    change s⁻¹ * A.normSq h p = 1
    rw [heq,inv_mul_cancel₀ hp.pos.ne']
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul,A.riesz_eq h p,div_eq_mul_inv,mul_comm]

def generators (B : K4 ≃+ M) : Option (Fin 3) → M
  | none => B top4
  | some i => B (col4 i)

theorem inject_rows (B : K4 ≃+ M) :
    Function.Injective (fun p : M →+ ℤ => fun i => p (generators B i)) := by
  intro p q h
  have ht : p (B top4) = q (B top4) := congrFun h none
  have hc : ∀ i, p (B (col4 i)) = q (B (col4 i)) := fun i => congrFun h (some i)
  ext x
  obtain ⟨u,rfl⟩ := B.surjective x
  rw [row_eq4 p B u,row_eq4 q B u,ht]
  simp only [hc]

theorem rows_finite (h : A.Definite) (B : K4 ≃+ M) (R : ℝ) :
    Set.Finite {p : M →+ ℤ | A.normSq h p ≤ R} := by
  let c := fun i => A.e (generators B i)
  choose n hn using fun i => exists_int_gt (R*A.form (c i) (c i)+1)
  let box := Set.univ.pi (fun i => Set.Icc (-n i) (n i))
  have hbox : box.Finite := Set.Finite.pi (fun i => Set.finite_Icc _ _)
  apply (hbox.preimage (inject_rows B).injOn).subset
  intro p hp
  change A.normSq h p ≤ R at hp
  apply Set.mem_univ_pi.mpr
  intro i
  have ht := (A.upper h p (c i)).trans
    (mul_le_mul_of_nonneg_right hp (A.nonneg_real h _))
  have he : A.ext p (c i) = (p (generators B i):ℝ) := A.row p _
  rw [he] at ht
  have hs : -(n i:ℝ) ≤ p (generators B i) ∧
      (p (generators B i):ℝ) ≤ n i := by
    constructor <;> nlinarith [hn i, sq_nonneg ((p (generators B i):ℝ) - 1/2),
      sq_nonneg ((p (generators B i):ℝ) + 1/2)]
  change -n i ≤ p (generators B i) ∧ p (generators B i) ≤ n i
  exact_mod_cast hs

theorem least_exists (h : A.Definite) (B : K4 ≃+ M) (z : M)
    (hz : ∃ p : M →+ ℤ, ∃ k : ℤ, p z = 2*k+1) :
    ∃ (p : M →+ ℤ) (s : ℝ), A.LeastRow z p s := by
  classical
  obtain ⟨q,hq⟩ := hz
  let S := {p : M →+ ℤ | A.normSq h p ≤ A.normSq h q ∧ ∃ k : ℤ, p z = 2*k+1}
  have hf : S.Finite := (A.rows_finite h B (A.normSq h q)).subset (fun _ hp => hp.1)
  have hqS : q ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨le_rfl,hq⟩
  obtain ⟨p,hp,hmin⟩ := hf.toFinset.exists_min_image (A.normSq h) ⟨q,hqS⟩
  have he := hf.mem_toFinset.mp hp
  refine ⟨p,A.normSq h p,he.2,(A.bound_sharp h p z he.2).1,A.upper h p,?_⟩
  intro f hf' U hU
  apply le_trans _ ((A.bound_sharp h f z hf').2 U hU)
  rcases le_total (A.normSq h f) (A.normSq h q) with hle|hle
  · exact hmin _ (hf.mem_toFinset.mpr ⟨hle,hf'⟩)
  · exact he.1.trans hle

end Oda.Parity.Selling.Realization
