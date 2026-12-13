import H17

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

theorem int_of_real {x : L4} (hx : P.body B (embed x)) : P.holds B x := by
  refine ⟨hx.1,fun i => ?_⟩
  have := hx.2 i
  rw [Row.at_int] at this;exact_mod_cast this

theorem lock (i j : I) {r u v : R4} (hr : r ∈ P.axis) (hu : u ∈ P.axis)
    (hv : v ∈ P.axis) (hr' : extend (B i).n r ≠ 0) (hu' : extend (B i).n u = 0)
    (hu'' : extend (B j).n u ≠ 0) (hv' : extend (B i).n v = 0)
    (hv'' : extend (B j).n v = 0) : v = 0 := by
  obtain ⟨t,ht⟩ := P.line _ _ _ _ hr hu hv hr'
    (by rintro rfl;exact hu'' (map_zero _)) hu' hv'
  rw [ht,map_smul,smul_eq_mul] at hv''
  rw [ht,(mul_eq_zero.mp hv'').resolve_right hu'',zero_smul]

theorem cross (hg : P.regular B) {p r u : R4} (hp : P.body B p) (i j : I)
    (hi : (B i).r p = 0) (hj : (B j).r p = 0)
    (hr : r ∈ P.axis) (hu : u ∈ P.axis) (hr' : extend (B i).n r ≠ 0)
    (hu' : extend (B i).n u = 0) (hu'' : extend (B j).n u ≠ 0) :
    ∃ x, p = embed x := by
  obtain ⟨v,hv,hi',hj'⟩ := hg _ hp i j hi hj _ hr hr' _ hu hu' hu''
    (-(B i).s P.a) (-(B j).s P.a)
  refine ⟨P.a+v,sub_eq_zero.mp (P.lock B i j hr hu ?_ hr' hu' hu'' ?_ ?_)⟩
  · rw [map_add,← sub_sub]
    exact P.axis.sub_mem hp.1 hv
  · rw [Row.diff_real,hi,Row.at_int,Row.add,hi'];simp
  rw [Row.diff_real,hj,Row.at_int,Row.add,hj'];simp

end Pad

end Oda.Concrete.Planar

