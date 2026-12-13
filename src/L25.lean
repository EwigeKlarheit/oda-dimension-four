import L24

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

def Prescribe (S:Smooth V I) (z:L4) (i:I) (r:ℤ) :=
  ∀ d:R4, d≠0→S.normal i d=0→∃ t:ℝ,0≤t ∧
    ∃x:L4,Site V 1 x∧ S.sl i x=r∧ embed z+t • d-embed x∈hull V

omit [Fintype I] in
theorem Upside.opp (A:S.Upside i g) : S.normal g = -S.normal i := by
  have he: S.row g= -S.row i := by
    apply AddMonoidHom.ext;intro x
    have := A x
    have h:=A 0
    simp only [sl,map_zero] at this h
    rw [AddMonoidHom.neg_apply];omega
  rw [normal,normal,he,map_neg]

omit [Fintype I] in
theorem Upside.alternate (A:S.Upside i g) (hs:S.Prescribe z g r) :
    S.Prescribe z i (1-r):=by
  intro d hd hi
  obtain ⟨t,ht,x,hx,he,hf⟩:=hs d hd (by rw [A.opp,LinearMap.neg_apply,hi,neg_zero])
  exact ⟨t,ht,x,hx,by rw [A.flip x,he],hf⟩

theorem Outside.at_inner (R:S.Outside z i)
    (G:∀j p,S.InnerRim i j p → ∃x,Site V 1 x ∧ S.sl i x=r ∧ p-embed x∈hull V) :
    S.Prescribe z i r :=by
  intro d hd hi
  obtain ⟨t,ht,j,hj,_⟩:=R.exit d hd hi
  exact ⟨t,ht.le,G j _ hj⟩

theorem Outside.pair (R:S.Outside z i)
    (G:∀g,S.Outside z g → S.Prescribe z g 1)
    (A:S.Tall i→∀j p,S.InnerRim i j p → ∃x,Site V 1 x ∧ S.sl i x=0 ∧ p-embed x∈hull V) :
    S.Prescribe z i 0 ∧ S.Prescribe z i 1:=by
  refine ⟨?_,G i R⟩
  by_cases ht:S.Tall i
  · exact R.at_inner (A ht)
  obtain ⟨g,H⟩:=R.roof ht
  simpa only [sub_self] using H.alternate (G g (R.flipped H))

end Oda.Concrete.Smooth

