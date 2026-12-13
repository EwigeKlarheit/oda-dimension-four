import Digits

/-! Unit-adjoint geometry, dimension four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Frame
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {S : Smooth V I} {x : R4} (B : S.Frame x)

def cost (x : R4) (p : L4 →+ ℤ) (v : V) := extend p (embed v - x)
def deficit (p : L4 →+ ℤ) (v : V) := ∑ i, extend p (B.d i) * S.level (B.b i) v

theorem cost_add (p : L4 →+ ℤ) (v : V) :
    cost x p v + B.deficit p v = ∑ i, extend p (B.d i) := by
  unfold cost deficit
  rw [B.expand _ (embed v-x),←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,S.row_on,show S.normal (B.b i) x = _ from B.tight i,level]
  push_cast
  ring

theorem total (p : L4 →+ ℤ) (v w : V) :
    cost x p v + cost x (B.conjugate p) w + (B.deficit p v + B.deficit (B.conjugate p) w) = 4 := by
  rw [add_add_add_comm,B.cost_add,B.cost_add,←Finset.sum_add_distrib]
  simp [B.comp]

theorem whole_total (p : L4 →+ ℤ) (v w : V) :
    Whole (cost x p v + cost x (B.conjugate p) w) := by
  obtain ⟨k,hk⟩ := B.at_x (fun _ => 1)
  refine ⟨p v+B.conjugate p w-k,?_⟩
  simp only [cost,map_sub,extend_at,Int.cast_add,Int.cast_sub]
  rw [conjugate,map_sub,LinearMap.sub_apply,hk]
  ring

theorem single {p : L4 →+ ℤ} (hp : ∀ i, 0 ≤ extend p (B.d i))
    (v : V) (i : Fin 4) (hi : 1 ≤ S.level (B.b i) v) :
    extend p (B.d i) ≤ B.deficit p v := by
  apply (le_mul_of_one_le_right (hp i) (show (1:ℝ) ≤ S.level (B.b i) v by exact_mod_cast hi)).trans
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  exact mul_nonneg (hp _) (by unfold level; exact_mod_cast sub_nonneg.mpr (S.on_vertex (B.b j) v))

theorem get_support [Fintype I] (hx : S.adj x) (p : L4 →+ ℤ) (hp : ¬Whole (extend p x)) :
    ∃ v : V, 1 < cost x p v ∧
      (cost x p v < 2 → ∃ e, extend p = S.normal e ∧ S.row e v = S.height e) := by
  obtain ⟨v,hv,h⟩ := S.support hx p hp
  by_cases h' : cost x p v < 2
  · obtain ⟨e,he⟩ := h h'
    obtain ⟨w,hw⟩ := S.touches e
    refine ⟨w,hv.trans_le ?_,fun _ => ⟨e,he,hw⟩⟩
    rw [cost,he,map_sub,map_sub,S.row_on,S.row_on,hw]
    exact sub_le_sub (by exact_mod_cast S.on_vertex e v) le_rfl
  exact ⟨v,hv,fun h => (h' h).elim⟩

theorem facets [Fintype I] (hx : S.adj x) {p : L4 →+ ℤ} (hp : ¬Whole (extend p x))
    (h : ∀ i, 0 ≤ extend p (B.d i) ∧ extend p (B.d i) < 1) :
    ∃ (v w : V) (e e' : I), extend p = S.normal e ∧ S.row e v = S.height e ∧
      extend (B.conjugate p) = S.normal e' ∧ S.row e' w = S.height e' ∧
      B.deficit p v + B.deficit (B.conjugate p) w = 1 := by
  obtain ⟨v,hv,h₁⟩ := get_support hx p hp
  obtain ⟨w,hw,h₂⟩ := get_support hx (B.conjugate p) (B.conjugate_fract hp)
  obtain ⟨i,hi⟩ := B.nonzero hp v
  obtain ⟨j,hj⟩ := B.nonzero hp w
  have h₃ := (h i).1.trans (B.single (fun k => (h k).1) v i (by omega))
  have h₄ (k) : 0 < extend (B.conjugate p) (B.d k) := by
    rw [B.comp];exact sub_pos.mpr (h k).2
  have h₅ := (h₄ j).trans_le (B.single (fun k => (h₄ k).le) w j (by omega))
  have h₆ := B.total p v w
  obtain ⟨k,hk⟩ := B.whole_total p v w
  have hk₁ : (2:ℝ) < k := by linarith
  have hk₂ : (k:ℝ) < 4 := by linarith
  have hk₃ : 2 < k := by exact_mod_cast hk₁
  have hk₄ : k < 4 := by exact_mod_cast hk₂
  have hk₅ : k = 3 := by omega
  rw [hk₅] at hk
  norm_num at hk
  obtain ⟨e,he,hve⟩ := h₁ (by linarith)
  obtain ⟨e',he',hwe'⟩ := h₂ (by linarith)
  exact ⟨v,w,e,e',he,hve,he',hwe',by linarith⟩

end Oda.Concrete.Smooth.Frame
