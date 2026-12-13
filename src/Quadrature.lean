import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Finite quadrature for rank-weighted scores and a single simultaneous shift.
No independence assumptions or continuous probability machinery are required.
The interval is half-open; endpoints and coincident cuts are allowed.
-/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity

abbrev Avg := (ℝ → ℝ) →ₗ[ℝ] ℝ

def cut (t x : ℝ) : ℝ := if x < t then 1 else 0

structure Exact (S : Finset ℝ) (l u : ℝ) (F : Avg) : Prop where
  mass : ∀ c : ℝ, F (fun _ => c) = (u-l)*c
  tails : ∀ t ∈ S, F (cut t) = t-l
  mono : ∀ f g : ℝ → ℝ, (∀ x, l ≤ x → x < u → f x ≤ g x) → F f ≤ F g
  strict : l < u → ∀ f g : ℝ → ℝ, (∀ x, l ≤ x → x < u → f x < g x) → F f < F g

def atPoint (l : ℝ) : Avg where
  toFun f := f l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The evaluation box starts at l and ends just before the least remaining cut.
A zero-length box contributes zero. -/
theorem quadrature (S : Finset ℝ) (l u : ℝ) (hlu : l ≤ u)
    (hs : ∀ t ∈ S, l ≤ t ∧ t ≤ u) : ∃ F, Exact S l u F := by
  classical
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha : a ∈ S := S.min'_mem h
      have hla := (hs a ha).1
      have hau := (hs a ha).2
      have hrest : ∀ t ∈ S.erase a, a ≤ t ∧ t ≤ u := by
        intro t ht
        have ht' := (Finset.mem_erase.mp ht).2
        exact ⟨S.min'_le t ht', (hs t ht').2⟩
      obtain ⟨G,hg⟩ := ih (S.erase a) (Finset.erase_ssubset ha) a hau hrest
      refine ⟨(a-l) • atPoint l + G, ?_⟩
      constructor
      · intro c
        change (a-l)*c + G (fun _ => c) = _
        rw [hg.mass]; ring
      · intro t ht
        change (a-l)*cut t l + G (cut t) = _
        have hat : a ≤ t := S.min'_le t ht
        have hbox : (a-l)*cut t l = a-l := by
          rcases hla.eq_or_lt with e | e
          · rw [e, sub_self, zero_mul]
          · rw [cut, if_pos (e.trans_le hat), mul_one]
        rw [hbox]
        by_cases hta : t = a
        · subst t
          have he : G (cut a) = G (fun _ => 0) := by
            apply le_antisymm
            · apply hg.mono; intro x ax _
              simp [cut, not_lt.mpr ax]
            · apply hg.mono; intro x ax _
              simp [cut, not_lt.mpr ax]
          rw [he, hg.mass, mul_zero, add_zero]
        · rw [hg.tails t (Finset.mem_erase.mpr ⟨hta, ht⟩)]
          ring
      · intro f g hfg
        change (a-l)*f l + G f ≤ (a-l)*g l + G g
        apply add_le_add
        · rcases hla.eq_or_lt with e | e
          · simp [e]
          · exact mul_le_mul_of_nonneg_left (hfg l le_rfl (e.trans_le hau)) (sub_nonneg.mpr hla)
        · exact hg.mono f g (fun x hx => hfg x (hla.trans hx))
      · intro hlt f g hfg
        change (a-l)*f l + G f < (a-l)*g l + G g
        rcases hla.eq_or_lt with e | e
        · apply add_lt_add_of_le_of_lt
          · simp [e]
          · exact hg.strict (e ▸ hlt) f g (fun x hx => hfg x (hla.trans hx))
        · apply add_lt_add_of_lt_of_le
          · exact mul_lt_mul_of_pos_left (hfg l le_rfl hlt) (sub_pos.mpr e)
          · exact hg.mono f g (fun x hx hu => (hfg x (hla.trans hx) hu).le)
    · refine ⟨(u-l) • atPoint l, ?_⟩
      constructor
      · intro c; rfl
      · intro t ht; exact False.elim (h ⟨t,ht⟩)
      · intro f g hfg
        change (u-l)*f l ≤ (u-l)*g l
        rcases hlu.eq_or_lt with e | e
        · simp [e]
        · exact mul_le_mul_of_nonneg_left (hfg l le_rfl e) (sub_nonneg.mpr hlu)
      · intro hlt f g hfg
        exact mul_lt_mul_of_pos_left (hfg l le_rfl hlt) (sub_pos.mpr hlt)

variable {S : Finset ℝ} {l u : ℝ} {F : Avg}

theorem Exact.congr (h : Exact S l u F) {f g : ℝ → ℝ}
    (he : ∀ x, l ≤ x → x < u → f x = g x) : F f = F g :=
  le_antisymm (h.mono f g (fun x a b => (he x a b).le))
    (h.mono g f (fun x a b => (he x a b).ge))

theorem Exact.sample (h : Exact S 0 1 F) (f : ℝ → ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ f x ≤ F f := by
  by_contra! hn
  have bad := h.strict zero_lt_one (fun _ => F f) f hn
  rw [h.mass] at bad
  linarith

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (F : Avg) :
    F (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, F (f i) := by
  rw [← map_sum]
  congr 1
  ext x
  simp

theorem avg_scale (F : Avg) (c : ℝ) (f : ℝ → ℝ) :
    F (fun x => c * f x) = c * F f := F.map_smul c f

theorem avg_add (F : Avg) (f g : ℝ → ℝ) :
    F (fun x => f x + g x) = F f + F g := F.map_add f g

theorem avg_sub (F : Avg) (f g : ℝ → ℝ) :
    F (fun x => f x - g x) = F f - F g := F.map_sub f g

end Oda.Parity

