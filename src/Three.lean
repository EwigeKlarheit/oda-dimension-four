import Selling
import Leverage
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

variable {M : Type*} [AddCommGroup M] {a b c d : M}

def build (a b c : M) : (Fin 3 → ℤ) →+ M :=
  AddMonoidHom.mk' (fun m => m 0 • a + m 1 • b + m 2 • c) (by
    intro x y
    simp only [Pi.add_apply,add_zsmul]
    abel)

def basis (H : Basis3 a b c) : (Fin 3 → ℤ) ≃+ M :=
  AddEquiv.ofBijective (build a b c) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro m hm
      obtain ⟨h0,h1,h2⟩ := H.independent (m 0) (m 1) (m 2) hm
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro x
      obtain ⟨u,v,w,h⟩ := H.spans x
      exact ⟨![u,v,w],h⟩)

/-- The last superbase coefficient is set to zero. -/
def diff : (Fin 3 → ℤ) →+ (Fin 6 → ℤ) :=
  AddMonoidHom.mk' (fun m => ![m 0 - m 1,m 0 - m 2,m 1 - m 2,m 0,m 1,m 2]) (by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring)

def weights (G : Metric M) (a b c d : M) : Fin 6 → ℝ :=
  ![-G.g a b,-G.g a c,-G.g b c,-G.g a d,-G.g b d,-G.g c d]

theorem gram (G : Metric M) (H : Basis3 a b c) (hd : a+b+c+d = 0) (x : M) :
    G.g x x = ∑ i, weights G a b c d i * (diff ((basis H).symm x) i : ℝ)^2 := by
  obtain ⟨m,rfl⟩ := (basis H).surjective x
  rw [AddEquiv.symm_apply_apply]
  have h := eq_neg_of_add_eq_zero_right hd
  change G.g (m 0 • a + m 1 • b + m 2 • c) (m 0 • a + m 1 • b + m 2 • c) = _
  rw [h,Fin.sum_univ_six]
  simp only [weights,diff,AddMonoidHom.mk'_apply,map_add,map_zsmul,
    AddMonoidHom.add_apply,AddMonoidHom.smul_apply,map_neg,zsmul_eq_mul,
    G.symm b a,G.symm c a,G.symm c b]
  simp
  ring

theorem short_representative (H : Basis3 a b c) (z : M) :
    ∃ w : M, ∀ i, let k := diff ((basis H).symm (z + (2:ℤ) • w)) i
                  k = 0 ∨ k = 1 ∨ k = -1 := by
  let m := (basis H).symm z
  let r (i : Fin 3) := -(m i / 2)
  refine ⟨basis H r, ?_⟩
  intro i
  rw [map_add,map_zsmul,AddEquiv.symm_apply_apply]
  have he : (basis H).symm z + (2:ℤ) • r = (fun i => m i % 2) := by
    funext j
    change m j + 2 * -(m j / 2) = m j % 2
    omega
  rw [he]
  have h0 := Int.emod_two_eq_zero_or_one (m 0)
  have h1 := Int.emod_two_eq_zero_or_one (m 1)
  have h2 := Int.emod_two_eq_zero_or_one (m 2)
  fin_cases i <;> simp [diff] <;> omega

/-- Rank-three Parseval representation by six nonnegative weighted
integral differences. The selected parity representative is fixed before
the dual estimates. -/
theorem decomposition (G : Metric M) (H : Basis3 a b c) (z : M) :
    ∃ (f : Fin 6 → M →+ ℤ) (p : Fin 6 → ℝ) (w : M), (∀ i, 0 ≤ p i) ∧
      (∀ x, G.g x x = ∑ i, p i * (f i x : ℝ)^2) ∧
      ∀ i, f i (z + (2:ℤ) • w) = 0 ∨ f i (z + (2:ℤ) • w) = 1 ∨
        f i (z + (2:ℤ) • w) = -1 := by
  obtain ⟨i,j,k,l,h,hb,hij,hik,hil,hjk,hjl,hkl⟩ := obtuse G H
  obtain ⟨w,hw⟩ := short_representative hb z
  let f (t : Fin 6) : M →+ ℤ :=
    AddMonoidHom.mk' (fun x => diff ((basis hb).symm x) t) (by intro x y; simp)
  refine ⟨f,weights G i j k l,w,?_,gram G hb h.sum,hw⟩
  intro t
  fin_cases t <;> simp [weights] <;> assumption

end Oda.Parity.Selling
