import Concrete

/-! Ordinary smooth presentations, independent of the target z.
The normals at each vertex separate vectors and have integral dual steps.
The normalized doubled chart used by the parity argument is a consequence. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly

variable {V : Finset L4} {I : Type*}

/-- An exact H/V-presentation, with the local unimodular smoothness test.
Only active steps are data of significance. -/
structure Smooth (V : Finset L4) (I : Type*) where
  nonempty : V.Nonempty
  row : I → L4 →+ ℤ
  height : I → ℤ
  exact_hull : ∀ x, x ∈ hull V ↔ ∀ i, extend (row i) x ≤ height i
  touches : ∀ i, ∃ v : V, row i v = height i
  edge : V → I → L4
  dual : ∀ (v : V) i, row i v = height i → row i (edge v i) = -1
  off : ∀ (v : V) i j, row i v = height i → row j v = height j → i ≠ j → row i (edge v j) = 0
  separates : ∀ v : V, ∀ x : R4, (∀ i, row i v = height i → extend (row i) x = 0) → x = 0

namespace Smooth
variable (S : Smooth V I)

def step (v : V) (i : I) := if S.row i v = S.height i then S.edge v i else 0
def D (z : L4) (i : I) := 2*S.height i - S.row i z
def normal (i : I) := extend (S.row i)

theorem vertex (v : V) : embed4 v ∈ hull V :=
  subset_convexHull ℝ _ (show embed4 v ∈ embed4 '' (V : Set L4) from ⟨v,v.property,rfl⟩)

theorem D_eq (z : L4) (i : I) :
    (S.D z i:ℝ) = depth z standard.e S.normal (fun i => S.height i) i := by
  change ((2*S.height i - S.row i z:ℤ):ℝ) = 2 * (S.height i:ℝ) - extend (S.row i) (embed z)
  rw [extend_at]
  push_cast
  rfl

theorem act (z : L4) (v : V) (i : I) :
    S.normal i (doubled embed z (fun v : V => v.val) v) = S.D z i ↔
    S.row i v = S.height i := by
  simp only [normal,doubled,map_add,map_sub,extend_at,D]
  push_cast
  constructor
  · intro h
    exact_mod_cast (show (S.row i v:ℝ) = S.height i by linarith)
  · intro h; rw [h]; ring

theorem at_step (v : V) (i : I) (hi : S.row i v = S.height i) :
    S.normal i (embed (S.step v i)) = -1 := by
  rw [normal,step,if_pos hi,extend_at,S.dual v i hi]
  simp

theorem off_step (v : V) (i j : I) (hi : S.row i v = S.height i) (hne : i ≠ j) :
    S.normal i (embed (S.step v j)) = 0 := by
  rw [normal,step,extend_at]
  split
  · rename_i hj; rw [S.off v i j hi hj hne]; simp
  simp

theorem expansion [Fintype I] (v : V) (x : R4) :
    x = ∑ i, (-S.normal i x) • embed (S.step v i) := by
  apply sub_eq_zero.mp
  apply S.separates v
  intro i hi
  change S.normal i _ = 0
  rw [map_sub,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,smul_eq_mul,S.at_step v i hi]
    ring
  · intro j _ hji
    rw [map_smul,S.off_step v i j hi hji.symm,smul_zero]
  simp

def shift (z : L4) : R4 →ᵃ[ℝ] R4 where
  toFun := fun x => x+x-embed z
  linear := LinearMap.id + LinearMap.id
  map_vadd' := by intro p v; change (v+p)+(v+p)-_ = v+v+(p+p-_); abel

theorem chart [Fintype I] (z : L4) :
    Chart embed z (fun v : V => v.val) S.step S.normal (S.D z) where
  feasible := by
    intro v i
    have h : S.normal i (embed v) ≤ S.height i := (S.exact_hull _).mp (vertex v) i
    rw [doubled,map_sub,map_add,S.D_eq]
    change S.normal i (embed v) + S.normal i (embed v) - S.normal i (embed z)
      ≤ 2*(S.height i:ℝ) - S.normal i (embed z)
    linarith
  covered := by
    intro y hy
    let x := (1/2:ℝ) • (y+embed z)
    have hx : x ∈ hull V := by
      apply (S.exact_hull _).mpr
      intro i
      have h := hy i
      rw [S.D_eq] at h
      change S.normal i y ≤ 2*(S.height i:ℝ)-S.normal i (embed z) at h
      change S.normal i ((1/2:ℝ) • (y+embed z)) ≤ S.height i
      rw [map_smul,map_add,smul_eq_mul]
      linarith
    have hs : shift z '' (embed4 '' (V : Set L4)) =
        Set.range (doubled embed z (fun v : V => v.val)) := by
      ext t
      constructor
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨⟨v,hv⟩,rfl⟩
      · rintro ⟨v,rfl⟩
        exact ⟨_,⟨v,v.property,rfl⟩,rfl⟩
    rw [← hs,← AffineMap.image_convexHull]
    refine ⟨x,hx,?_⟩
    change x+x-embed z=y
    unfold x
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul,add_sub_cancel_right]
  inactive := fun v i h => if_neg (mt (S.act z v i).mpr h)
  diag := fun v i h => S.at_step v i ((S.act z v i).mp h)
  off := fun v i j h => S.off_step v i j ((S.act z v i).mp h)
  expand := S.expansion

theorem deep [Fintype I] (z : L4) (hd : ∀ i, 4 ≤ S.D z i) : Split V z := by
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  obtain ⟨x,y,hx,hy,he⟩ := split_deep (A := standard) basis4 (S.chart z) (S.D_eq z) hd
  exact ⟨x,y,one_site.mpr ((S.exact_hull _).mpr hx),
    one_site.mpr ((S.exact_hull _).mpr hy),he⟩

end Smooth
end Oda.Concrete

