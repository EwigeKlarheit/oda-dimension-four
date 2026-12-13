import H30

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

variable [Fintype I]

theorem step_small (v : V) (i : I) :
    -1 ≤ W.p (S.step v i) ∧ W.p (S.step v i) ≤ 1 := by
  have := W.unit v i
  change -1 ≤ -(W.p (S.step v i)) ∧ -(W.p (S.step v i)) ≤ 1 at this
  omega

variable (S) in
omit [Fintype I] in
theorem int_off {v : V} {i : I} (hi : S.row i v = S.height i) {j : I} (h : i ≠ j) :
    S.row i (S.step v j) = 0 := by
  have := S.off_step v i j hi h;rw [normal,extend_at] at this;exact_mod_cast this

variable (S) in
omit [Fintype I] in
theorem int_at {v : V} {i : I} (hi : S.row i v = S.height i) :
    S.row i (S.step v i) = -1 := by rw [step,if_pos hi,S.dual _ _ hi]

theorem small_unit {R : S.Ridge} (hR : W.frame U R) (k : I)
    (hk : S.row k R.v = S.height k)
    (m : L4) (h₁ : S.row R.a m = 0) (h₂ : S.row R.b m = 0)
    (hs : ∀ i, -1 ≤ W.p m * U.p (S.step R.v i) - W.p (S.step R.v i) * U.p m ∧
      W.p m * U.p (S.step R.v i) - W.p (S.step R.v i) * U.p m ≤ 1) :
    -1 ≤ S.row k m ∧ S.row k m ≤ 1 := by
  have ho : W.onto2 U R := by
    intro a b
    obtain ⟨x,hx,hx',hc,hd⟩ := hR a b 0 0
    exact ⟨x,⟨hc,hd⟩,hx,hx'⟩
  obtain ⟨i,j,hi,hj,hd⟩ := W.plane U R ho
  have hn : i ≠ j := by intro he;subst j;rw [sub_self] at hd;omega
  let a := S.step R.v i
  let b := S.step R.v j
  let s := W.p m*U.p b-W.p b*U.p m
  let t := W.p m*U.p a-W.p a*U.p m
  have ht {v : L4} (hv : R.free (embed v)) : S.row R.a v = 0 ∧ S.row R.b v = 0 := by
    unfold Ridge.free normal at hv
    rw [extend_at,extend_at] at hv
    exact_mod_cast hv
  have he : m = s • a - t • b := by
    change W.p a * U.p b - W.p b * U.p a = 1 at hd
    refine W.integral_ext U hR ?_ ?_ ?_ ?_ <;>
      rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
    · unfold s t;linear_combination -W.p m * hd
    · unfold s t;linear_combination -U.p m * hd
    · rw [h₁,(ht (v:=a) hi).1,(ht (v:=b) hj).1];ring
    rw [h₂,(ht (v:=a) hi).2,(ht (v:=b) hj).2];ring
  have hs' : -1 ≤ s ∧ s ≤ 1 := hs j
  have ht' : -1 ≤ t ∧ t ≤ 1 := hs i
  rw [he,map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
  unfold a b
  by_cases h : k=i
  · subst k;rw [int_at S hk,int_off S hk hn];omega
  rw [int_off S hk h]
  by_cases h' : k=j
  · subst k;rw [int_at S hk];omega
  rw [int_off S hk h'];omega

end Oda.Concrete.Smooth.Walls

