import H25

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

theorem thin (h : W.pair U) (f : R4 →ₗ[ℝ] ℝ) (r u v : R4) (hr : r ∈ W.vert U)
    (hu : u ∈ W.vert U) (hv : v ∈ W.vert U)
    (hr' : f r ≠ 0) (hn : u ≠ 0) (hu' : f u = 0) (hv' : f v = 0) :
    ∃ t : ℝ, v = t • u := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  change u k ≠ 0 at hk
  let g : R4 →ₗ[ℝ] ℝ := LinearMap.proj k
  have hm := W.wide U (f:=f) (g:=g) h hr hu hr' hu' hk
  rw [on_vert] at hu hv
  refine ⟨g v/g u,W.determine U hm ?_ ?_ ?_ ?_⟩ <;>
    simp [hu,hv,hu',hv',div_mul_cancel₀ _ (show g u ≠ 0 from hk)]

def frame (R : S.Ridge) := W.four U (S.normal R.a) (S.normal R.b)

theorem pick (h : W.pair U) (v : V) : ∃ R : S.Ridge, W.frame U R := by
  obtain ⟨r,hr,hr',_⟩ := W.space U 0
  obtain ⟨i,hi,hi'⟩ : ∃ i, S.row i v = S.height i ∧ S.normal i r ≠ 0 := by
    by_contra! h;exact hr' (S.separates v r h)
  obtain ⟨u,hu,hu',hu''⟩ := W.space U (S.normal i)
  obtain ⟨j,hj,hj'⟩ : ∃ j, S.row j v = S.height j ∧ S.normal j u ≠ 0 := by
    by_contra! h;exact hu' (S.separates v u h)
  exact ⟨⟨v,i,j,hi,hj⟩,W.wide U h hr hu hi' hu'' hj'⟩

theorem grid [Fintype I] {R : S.Ridge} (h : W.frame U R) (a b c d : ℤ) :
    ∃ x : L4, W.p x = a ∧ U.p x = b ∧ S.row R.a x = c ∧ S.row R.b x = d := by
  have ht : W.onto2 U R := by
    intro u v
    obtain ⟨x,hx,hx',hx'',hx'''⟩ := h u v 0 0
    exact ⟨x,⟨hx'',hx'''⟩,hx,hx'⟩
  have hn : R.a ≠ R.b := by
    intro he
    obtain ⟨x,_,_,h₁,h₂⟩ := h 0 0 0 1
    rw [he,h₂] at h₁;exact one_ne_zero h₁
  let y := (-c) • S.edge R.v R.a + (-d) • S.edge R.v R.b
  obtain ⟨x,hx,hx',hw,hu⟩ := W.two_lift U R ht (a-W.p y) (b-U.p y)
  refine ⟨x+y,by rw [map_add,hw,sub_add_cancel],by rw [map_add,hu,sub_add_cancel],?_⟩
  simp only [y,map_add,map_zsmul,hx,hx',S.dual R.v _ R.ha,S.dual R.v _ R.hb,
    S.off R.v _ _ R.ha R.hb hn,S.off R.v _ _ R.hb R.ha hn.symm]
  simp

end Oda.Concrete.Smooth.Walls

