import H35

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (M : (A.pad h).Tip (bank S))

def Kind (a b : ℤ) (k : I) :=
  (bank S k).s M.x = 0 ∧ (bank S k).n M.d = a ∧ (bank S k).n M.e = b

theorem compare {a b : ℤ} {k l : I} (hk : Kind M a b k) (hl : Kind M a b l)
    {q : L4} (hq : embed q ∈ W.vert U) : (bank S k).n q = (bank S l).n q := by
  rw [slope M (k:=k) hq,slope M (k:=l) hq,hk.2.1,hk.2.2,hl.2.1,hl.2.2]

theorem carrier {a b : ℤ} {k : I} (hk : Kind M a b k) (σ : ℤ) :
    ∃ i, Kind M a b i ∧ ∀ q : L4, W.p q = σ → U.p q = σ →
      ∀ j, Kind M a b j → (bank S i).n q ≤ (bank S j).n q := by
  classical
  obtain ⟨v,hv⟩ := common S (root M)
  let R : S.Ridge := ⟨v,M.i,M.j,hv M.i (by rw [Row.at_int,M.tight,Int.cast_zero]),
    hv M.j (by rw [Row.at_int,M.join,Int.cast_zero])⟩
  obtain ⟨x,hx,hx',_,_⟩ := W.grid U (R:=R) (slot M) σ σ 0 0
  let C := Finset.univ.filter (Kind M a b)
  obtain ⟨i,hi,hw⟩ := Finset.exists_min_image C (fun i => (bank S i).n x)
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have hi' := (Finset.mem_filter.mp hi).2
  refine ⟨i,hi',?_⟩
  intro q hw' hu j hj
  have := hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have h₁ := compare M hi' hj (q:=q-x) (by simp [on_vert,at_vec,hw',hu,hx,hx'])
  rw [map_sub,map_sub] at h₁;omega

structure Chosen (σ : ℤ) where
  route : W.Track U M.x σ
  left : Kind M 1 0 route.i
  right : Kind M 0 1 route.j
  minimum : ∀ k, Kind M 1 0 k ∨ Kind M 0 1 k → 0 ≤ (bank S k).n route.m

theorem balance (σ : ℤ) : Nonempty (Chosen M σ) := by
  obtain ⟨i,hi,hi'⟩ := carrier M (k:=M.i) (a:=1) (b:=0) ⟨M.tight,M.di,M.ei⟩ σ
  obtain ⟨j,hj,hj'⟩ := carrier M (k:=M.j) (a:=0) (b:=1) ⟨M.join,M.dj,M.ej⟩ σ
  obtain ⟨v,hv⟩ := common S (root M)
  let R : S.Ridge := ⟨v,i,j,hv i (by rw [Row.at_int,hi.1,Int.cast_zero]),
    hv j (by rw [Row.at_int,hj.1,Int.cast_zero])⟩
  have hr := W.slot_of_steps U h (upright M) (lateral M) hi.2.1 hi.2.2 hj.2.2
  obtain ⟨q,hw,hu,hq,hq'⟩ := W.grid U (R:=R) hr σ σ 0 0
  have h₁ : (bank S i).n q = 0 := neg_eq_zero.mpr hq
  have h₂ : (bank S j).n q = 0 := neg_eq_zero.mpr hq'
  refine ⟨⟨⟨i,j,q,hr,hi.1,hj.1,hw,hu,h₁,h₂⟩,hi,hj,?_⟩⟩
  rintro k (hk|hk)
  · exact h₁.ge.trans (hi' q hw hu k hk)
  exact h₂.ge.trans (hj' q hw hu k hk)

end Over

end Oda.Concrete.Smooth.Walls

