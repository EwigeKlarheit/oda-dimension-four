import Quadrature
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Abel

/-!
Selling reduction in rank three. The lattice is an additive group; a list
is a superbase iff it generates, sums to zero, and its only integral
relations have all coefficients equal. No pre-existing reduced basis is
assumed. The metric has finite closed balls, as required of a lattice.
-/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Selling

variable {M : Type*} [AddCommGroup M]

structure Basis3 (a b c : M) : Prop where
  spans : ∀ x : M, ∃ u v w : ℤ, u • a + v • b + w • c = x
  independent : ∀ u v w : ℤ, u • a + v • b + w • c = 0 → u = 0 ∧ v = 0 ∧ w = 0

structure Super (a b c d : M) : Prop where
  sum : a + b + c + d = 0
  spans : ∀ x : M, ∃ u v w t : ℤ, u • a + v • b + w • c + t • d = x
  relation : ∀ u v w t : ℤ, u • a + v • b + w • c + t • d = 0 → u = v ∧ v = w ∧ w = t

variable {a b c d : M}

theorem complete (H : Basis3 a b c) : Super a b c (-(a+b+c)) where
  sum := add_neg_cancel _
  spans x := by
    obtain ⟨u,v,w,h⟩ := H.spans x
    exact ⟨u,v,w,0,by simpa using h⟩
  relation u v w t h := by
    have h' : (u-t) • a + (v-t) • b + (w-t) • c = (0:M) := by
      rw [← h]
      simp only [sub_zsmul, zsmul_neg, zsmul_add]
      abel
    obtain ⟨_,_,_⟩ := H.independent _ _ _ h'
    omega

theorem Super.basis (H : Super a b c d) : Basis3 a b c where
  spans x := by
    obtain ⟨u,v,w,t,h⟩ := H.spans x
    refine ⟨u-t,v-t,w-t,?_⟩
    have hd : d = -(a+b+c) := eq_neg_of_add_eq_zero_right H.sum
    rw [← h,hd]
    simp only [sub_zsmul, zsmul_neg, zsmul_add]
    abel
  independent u v w h := by
    obtain ⟨_,_,_⟩ := H.relation u v w 0 (by simpa using h)
    omega

theorem Super.swap12 (H : Super a b c d) : Super b a c d where
  sum := by rw [add_comm b a, H.sum]
  spans x := by
    obtain ⟨u,v,w,t,h⟩ := H.spans x
    exact ⟨v,u,w,t,by rw [add_comm (v • b),h]⟩
  relation u v w t h := by
    obtain ⟨_,_,_⟩ := H.relation v u w t (by rw [add_comm (v • a),h])
    omega

theorem Super.swap23 (H : Super a b c d) : Super a c b d where
  sum := by rw [add_right_comm a c b, H.sum]
  spans x := by
    obtain ⟨u,v,w,t,h⟩ := H.spans x
    exact ⟨u,w,v,t,by rw [add_right_comm (u • a) (w • c),h]⟩
  relation u v w t h := by
    obtain ⟨_,_,_⟩ := H.relation u w v t (by rw [add_right_comm (u • a) (w • b),h])
    omega

theorem Super.swap34 (H : Super a b c d) : Super a b d c where
  sum := by rw [add_right_comm (a+b) d c, H.sum]
  spans x := by
    obtain ⟨u,v,w,t,h⟩ := H.spans x
    exact ⟨u,v,t,w,by rw [add_right_comm (u • a + v • b) (t • d),h]⟩
  relation u v w t h := by
    obtain ⟨_,_,_⟩ := H.relation u v t w (by rw [add_right_comm (u • a + v • b) (t • c),h])
    omega

theorem Super.flip (H : Super a b c d) : Super (-a) b (c+a) (d+a) where
  sum := by rw [← H.sum]; abel
  spans x := by
    obtain ⟨u,v,w,t,h⟩ := H.spans x
    refine ⟨-u+w+t,v,w,t,?_⟩
    rw [← h]
    simp only [add_zsmul, zsmul_neg, neg_zsmul, zsmul_add]
    abel
  relation u v w t h := by
    have h' : (-u+w+t) • a + v • b + w • c + t • d = (0:M) := by
      rw [← h]
      simp only [add_zsmul, zsmul_neg, neg_zsmul, zsmul_add]
      abel
    obtain ⟨_,_,_⟩ := H.relation _ _ _ _ h'
    omega

structure Metric (M : Type*) [AddCommGroup M] where
  g : M →+ M →+ ℝ
  symm : ∀ x y, g x y = g y x
  nn : ∀ x, 0 ≤ g x x
  discrete : ∀ R : ℝ, Set.Finite {x | g x x ≤ R}

variable (G : Metric M)
def weight (a b c d : M) := G.g a a + G.g b b + G.g c c + G.g d d

structure Minimal (a b c d : M) : Prop extends Super a b c d where
  optimal : ∀ i j k l, Super i j k l → weight G a b c d ≤ weight G i j k l

variable {G}

theorem Minimal.swap12 (H : Minimal G a b c d) : Minimal G b a c d where
  toSuper := H.toSuper.swap12
  optimal i j k l h := by
    have hh := H.optimal i j k l h
    unfold weight at hh ⊢
    linarith

theorem Minimal.swap23 (H : Minimal G a b c d) : Minimal G a c b d where
  toSuper := H.toSuper.swap23
  optimal i j k l h := by
    have hh := H.optimal i j k l h
    unfold weight at hh ⊢
    linarith

theorem Minimal.swap34 (H : Minimal G a b c d) : Minimal G a b d c where
  toSuper := H.toSuper.swap34
  optimal i j k l h := by
    have hh := H.optimal i j k l h
    unfold weight at hh ⊢
    linarith

theorem Minimal.nonpos (H : Minimal G a b c d) : G.g a b ≤ 0 := by
  have he : G.g a (a+b+c+d) = 0 := by rw [H.sum,map_zero]
  have hh := H.optimal _ _ _ _ H.toSuper.flip
  simp only [weight,map_add,map_neg,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,neg_neg] at he hh
  linarith [G.symm c a,G.symm d a]

theorem minimize (G : Metric M) (H : Super a b c d) : ∃ i j k l, Minimal G i j k l := by
  classical
  let R := weight G a b c d
  let w (s : M × M × M × M) := weight G s.1 s.2.1 s.2.2.1 s.2.2.2
  let T := {s : M × M × M × M | Super s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ w s ≤ R}
  have hfin : T.Finite := by
    have h := G.discrete R
    refine (h.prod (h.prod (h.prod h))).subset ?_
    rintro ⟨i,j,k,l⟩ ⟨_,hw⟩
    change G.g i i + G.g j j + G.g k k + G.g l l ≤ R at hw
    change G.g i i ≤ R ∧ G.g j j ≤ R ∧ G.g k k ≤ R ∧ G.g l l ≤ R
    constructor
    · linarith [G.nn j,G.nn k,G.nn l]
    constructor
    · linarith [G.nn i,G.nn k,G.nn l]
    constructor
    · linarith [G.nn i,G.nn j,G.nn l]
    · linarith [G.nn i,G.nn j,G.nn k]
  have hne : hfin.toFinset.Nonempty :=
    ⟨(a,b,c,d),hfin.mem_toFinset.mpr ⟨H,le_rfl⟩⟩
  obtain ⟨⟨i,j,k,l⟩,hm,hopt⟩ := Finset.exists_min_image hfin.toFinset w hne
  obtain ⟨hi,hw⟩ := hfin.mem_toFinset.mp hm
  refine ⟨i,j,k,l,hi,?_⟩
  intro i' j' k' l' h'
  by_cases e : weight G i' j' k' l' ≤ R
  · exact hopt (i',j',k',l') (hfin.mem_toFinset.mpr ⟨h',e⟩)
  · exact hw.trans (le_of_not_ge e)

/-- Rank-three Selling reduction, with existence of the minimizer proved
from finite metric balls and all six sign inequalities explicit. -/
theorem obtuse (G : Metric M) (H : Basis3 a b c) :
    ∃ i j k l, Super i j k l ∧ Basis3 i j k ∧
      G.g i j ≤ 0 ∧ G.g i k ≤ 0 ∧ G.g i l ≤ 0 ∧
      G.g j k ≤ 0 ∧ G.g j l ≤ 0 ∧ G.g k l ≤ 0 := by
  obtain ⟨i,j,k,l,h⟩ := minimize G (complete H)
  exact ⟨i,j,k,l,h.toSuper,h.toSuper.basis,h.nonpos,h.swap23.nonpos,
    h.swap34.swap23.nonpos,h.swap12.swap23.nonpos,h.swap12.swap34.swap23.nonpos,
    h.swap23.swap12.swap34.swap23.nonpos⟩

end Oda.Parity.Selling
