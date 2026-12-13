import K77

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- At a fixed set of retained sides, every actual supporting direction is largest at a
vertex of the section, and has nonnegative slack cost on every free axis there. -/
theorem frozen_top {T : I→Prop} (h₀ : ∃ v:V, ∀ j, T j → S.level j v=0) (p : L4 →+ ℤ) :
    ∃ v:V, (∀ j, T j → S.level j v=0) ∧ ∀ j, ¬T j → 0 ≤ S.speed v p j := by
  classical
  let W := Finset.univ.filter (fun v : V => ∀ j, T j → S.level j v=0)
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨v,hv,ht⟩ := W.exists_max_image (fun w => p w)
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  have h₁ := (Finset.mem_filter.mp hv).2
  refine ⟨v,h₁,?_⟩
  intro j hn
  by_contra! h
  have hj := S.live _ _ _ h.ne
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v j hj
  have hi (l:I) (hl:T l) := S.base_edge (h₁ l hl) hj (show j≠l by rintro rfl;contradiction) hw
  have hp : p w ≤ p v := ht w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at hp
  unfold speed at h
  have := mul_pos (by omega : 0 < k) (by omega : 0 < p (S.step v j))
  omega

omit [Fintype I] in
theorem inactive (S : Smooth V I) (p : L4 →+ ℤ) (hj:S.level j v≠0) :
    S.speed v p j=0 := not_not.mp (mt (S.live v p j) (mt (S.level_zero _ _).mpr hj))

/-- A complete list of local costs suffices if, at each maximizing chart, some actual
sample is below the proposed site in all free coordinates. -/
theorem chart_criterion {T : I→Prop} (h₀ : ∃ v:V, ∀ j, T j → S.level j v=0)
    (h : ∀ v:V, (∀ j,T j → S.level j v=0) → ∃ d,Site V 1 d ∧
      ∀ j,S.level j v=0 → S.sl j d≤S.sl j x ∧ (T j → S.sl j d=S.sl j x)) : Site V 1 x := by
  apply (S.sl_iff _).mpr
  intro g
  obtain ⟨v,hv,ht⟩ := frozen_top h₀ (S.row g)
  obtain ⟨d,hd,hm⟩ := h v hv
  have hp : S.deficit v (S.row g) d ≤ S.deficit v (S.row g) x := by
    apply Finset.sum_le_sum;intro j _
    change S.speed v (S.row g) j * S.sl j d ≤ S.speed v (S.row g) j * S.sl j x
    by_cases hj : S.level j v=0
    · by_cases hf : T j
      · rw [(hm j hj).2 hf]
      exact mul_le_mul_of_nonneg_left (hm j hj).1 (ht _ hf)
    rw [S.inactive _ hj]
    simp
  rw [S.deficit_eq,S.deficit_eq] at hp
  have := (S.sl_iff _).mp hd g
  unfold sl at *;omega

end Oda.Concrete.Smooth

