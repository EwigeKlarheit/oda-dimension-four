import Tied

/-! The interior lattice hull and the cutting simplex of a fractional corner. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} (S : Smooth V I)

def core := convexHull ℝ (embed '' {v : L4 | S.adj (embed v)})

theorem adj_convex : Convex ℝ {x | S.adj x} := by
  intro x hx y hy a b ha hb he i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)).trans
  rw [←add_mul,he,one_mul]

namespace Frame
variable {S} {x : R4} (B : S.Frame x)

def slack (y : R4) (i : Fin 4) := (S.height (B.b i):ℝ) - 1 - S.normal (B.b i) y
def cut (y : R4) := ∑ i, B.slack y i

theorem at_apex : B.cut x = 0 := by
  unfold cut
  exact Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr (B.tight i).symm

theorem cut_convex : Convex ℝ {y | 1 ≤ B.cut y} := by
  intro y hy z hz a b ha hb he
  have h (i) : B.slack (a • y + b • z) i = a*B.slack y i + b*B.slack z i := by
    simp only [slack,map_add,map_smul,smul_eq_mul]
    have hh := congrArg (fun u => u*((S.height (B.b i):ℝ)-1)) he
    dsimp at hh
    linarith
  change 1 ≤ B.cut _
  unfold cut
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  exact he.ge.trans (add_le_add (le_mul_of_one_le_right ha hy) (le_mul_of_one_le_right hb hz))

theorem ray_cut (y u : R4) (t : ℝ) :
    B.cut (y+t • u) = B.cut y - t * ∑ i,S.normal (B.b i) u := by
  unfold cut
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slack,slack,map_add,map_smul,smul_eq_mul]
  ring

namespace Bad
variable {B} (C : B.Bad)
include C

theorem kept {v : L4} (hv : S.adj (embed v)) : 1 ≤ B.cut (embed v) := by
  let f (k) := S.height (B.b k)-1 - S.row (B.b k) v
  have he (k) : B.slack (embed v) k = f k := by
    simp [f,slack,normal,extend_at]
  have h (k) : 0 ≤ f k := by
    have h' : (0:ℝ) ≤ f k := (sub_nonneg.mpr (hv (B.b k))).trans (he k).le
    exact_mod_cast h'
  have hh : ∃ k, 0 < f k := by
    by_contra! hn
    have hx : x = embed v := by
      apply B.ext
      intro k
      have hk := (he k).trans (show (f k:ℝ) = 0 by exact_mod_cast le_antisymm (hn k) (h k))
      exact (B.tight k).trans (sub_eq_zero.mp hk)
    exact C.frac ⟨S.row C.e v,(congrArg (S.normal C.e) hx).trans (extend_at _ _)⟩
  obtain ⟨k,hk⟩ := hh
  have hm := Finset.single_le_sum (f := f) (fun i _ => h i) (Finset.mem_univ k)
  have hh' : 1 ≤ ∑ i,f i := by omega
  unfold cut
  simp_rw [he]
  exact_mod_cast hh'

theorem section_core [Fintype I] (hx : S.adj x) {y : R4} (hy : S.adj y) (he : B.cut y = 1) : y ∈ S.core := by
  have h₀ (i) (_ : i ∈ Finset.univ) : 0 ≤ B.slack y i := sub_nonneg.mpr (hy _)
  have hm (i) (_ : i ∈ Finset.univ) : x-B.d i ∈ S.core :=
    subset_convexHull ℝ _ ⟨C.inner i,by
      change S.adj (embed (C.inner i))
      rw [C.inner_value]
      exact C.inward hx i,C.inner_value i⟩
  have hrep : y = ∑ i,B.slack y i • (x-B.d i) := by
    simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,show ∑ i,B.slack y i = 1 from he,one_smul]
    apply B.ext
    intro k
    rw [map_sub,map_sum,show S.normal (B.b k) x = _ from B.tight k]
    simp [map_smul,B.dual,slack]
  rw [hrep]
  exact (convex_convexHull ℝ _).sum_mem h₀ he hm

end Bad
end Frame

def cuts (y : R4) : Prop := ∀ {x}, S.adj x → ∀ (B : S.Frame x), B.Bad → 1 ≤ B.cut y

theorem core_kept {y : R4} (hy : y ∈ S.core) : S.adj y ∧ S.cuts y := by
  refine ⟨convexHull_min ?_ S.adj_convex hy,?_⟩
  · rintro _ ⟨v,hv,rfl⟩;exact hv
  intro x _ B C
  change y ∈ {w | 1 ≤ B.cut w}
  apply convexHull_min _ B.cut_convex hy
  rintro _ ⟨v,hv,rfl⟩
  exact C.kept hv

end Oda.Concrete.Smooth
