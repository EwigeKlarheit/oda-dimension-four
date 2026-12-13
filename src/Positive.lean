import Lattice
import Mathlib.Analysis.Convex.Cone.Extension

/-! A finite test for a simultaneous positive average, with arbitrarily
many constraints. The index set of constraints need not be finite. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity

variable {W I : Type*} (p : I → W → ℝ)

def TestCone : ConvexCone ℝ (W → ℝ) where
  carrier := {g | ∃ (ι : Type) (_ : Fintype ι) (f : ι → I) (a : ι → ℝ), (∀ i, 0 ≤ a i) ∧
    ∀ x, (∑ i, a i * p (f i) x) ≤ g x}
  smul_mem' c hc g hg := by
    obtain ⟨ι,hι,f,a,ha,hg⟩ := hg
    refine ⟨ι,hι,f,fun i => c*a i,fun i => mul_nonneg hc.le (ha i),fun x => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hg x) hc.le
  add_mem' g hg h hh := by
    obtain ⟨ι,hι,f,a,ha,hg⟩ := hg
    obtain ⟨κ,hκ,k,b,hb,hh⟩ := hh
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim f k,Sum.elim a b,?_,fun x => ?_⟩
    · rintro (i|j)
      · exact ha i
      · exact hb j
    · rw [Fintype.sum_sum_type]
      exact add_le_add (hg x) (hh x)

theorem nonneg_mem (g : W → ℝ) (hg : ∀ x, 0 ≤ g x) : g ∈ TestCone p := by
  refine ⟨Empty,inferInstance,Empty.elim,fun _ => 0,fun _ => le_rfl,fun x => ?_⟩
  simpa using hg x

theorem test_mem (i : I) : p i ∈ TestCone p := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => 1,fun _ => zero_le_one,fun x => ?_⟩
  simp

structure Average (W : Type*) where
  eval : (W → ℝ) →ₗ[ℝ] ℝ
  one : eval 1 = 1
  pos : ∀ g : W → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ eval g

namespace Average
variable (L : Average W)

theorem mono {g h : W → ℝ} (hh : ∀ x, g x ≤ h x) : L.eval g ≤ L.eval h := by
  have ht := L.pos (h-g) (fun x => sub_nonneg.mpr (hh x))
  rwa [map_sub,sub_nonneg] at ht

theorem const_eval (c : ℝ) : L.eval (fun _ => c) = c := by
  have he : (fun _ : W => c) = c • (1:W → ℝ) := by ext; simp
  rw [he,map_smul,L.one,smul_eq_mul,mul_one]

end Average

theorem average_exists [Fintype W] [Nonempty W]
    (h : ∀ (ι : Type) [Fintype ι] (f : ι → I) (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      ∀ t : ℝ, (∀ x, (∑ i, a i * p (f i) x) ≤ t) → 0 ≤ t) :
    ∃ L : Average W, ∀ i, 0 ≤ L.eval (p i) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty W›
  let c : ℝ →ₗ[ℝ] W → ℝ := LinearMap.const
  let g := (LinearMap.proj w : (W → ℝ) →ₗ[ℝ] ℝ).toPMap (LinearMap.range c)
  have hp : ∀ x : g.domain, (x:W → ℝ) ∈ TestCone p → 0 ≤ g x := by
    rintro ⟨x,hx⟩ hcone
    obtain ⟨t,rfl⟩ := (show x ∈ LinearMap.range c from hx)
    obtain ⟨ι,hι,f,a,ha,hg⟩ := hcone
    exact h ι f a ha t hg
  have hd : ∀ y : W → ℝ, ∃ x : g.domain, (x:W → ℝ) + y ∈ TestCone p := by
    intro y
    obtain ⟨u,_,hu⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
    refine ⟨⟨c (-y u),LinearMap.mem_range_self _ _⟩, nonneg_mem _ _ (fun x => ?_)⟩
    change 0 ≤ -y u + y x
    linarith [hu x (Finset.mem_univ _)]
  obtain ⟨L,hL,hn⟩ := riesz_extension (TestCone p) g hp hd
  have h1 : L 1 = 1 := hL ⟨c 1,LinearMap.mem_range_self _ _⟩
  exact ⟨⟨L,h1,fun y hy => hn y (nonneg_mem p y hy)⟩,fun i => hn _ (test_mem p i)⟩

end Oda.Parity
