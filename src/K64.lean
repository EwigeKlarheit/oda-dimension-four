import K63

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

omit L in
theorem opt (hg : ¬ S.meet i g) (hi : S.level i v = 0)
    (hx : ∀ j, S.adjacent i j → 0 ≤ S.sl j x)
    (he : S.sl i x= -1) (ht : ∀ j, j≠i → 0 ≤ S.speed v (S.row g) j) :
    0 < S.sl g x := by
  classical
  have hs (y : L4) (hy : ∀ j, S.adjacent i j → 0 ≤ S.sl j y) :
      S.speed v (S.row g) i*S.sl i y ≤ S.deficit v (S.row g) y := by
    unfold deficit sl
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),le_add_iff_nonneg_left]
    apply Finset.sum_nonneg
    intro j hj
    have hm := (Finset.mem_erase.mp hj).1
    by_cases vj : S.level j v=0
    · exact mul_nonneg (ht _ hm) (hy _ ⟨⟨v,hi,vj⟩,hm⟩)
    rw [speed,step,if_neg (mt (S.level_zero _ _).mpr vj),map_zero];simp
  have hn : 0 < S.sl g v := lt_of_le_of_ne (S.level_nonneg _ _)
    (fun hh => hg ⟨v,hi,hh.symm⟩)
  obtain ⟨w,hw⟩ := S.touches g
  have hm := hs w (fun j _ => S.level_nonneg _ _)
  have hp := hs x hx
  have h₁ := S.level_nonneg i w
  change 0≤S.sl i w at h₁
  rw [S.deficit_eq,hw] at hm
  rw [S.deficit_eq,he] at hp
  have hu : S.speed v (S.row g) i < 0 := by
    by_contra! hh
    unfold sl at hn
    linarith only [hn,hm,mul_nonneg hh h₁]
  unfold sl at hn ⊢;linarith

end Collar

end Oda.Concrete.Smooth

