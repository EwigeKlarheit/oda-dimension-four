import H11

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

structure Mount (i : I) (e : L4) where
  k : I
  x : L4
  d : L4
  hx : P.holds B x
  hx' : P.holds B (x+e)
  tight : (B i).s x = 0
  join : (B k).s x = 0
  hd : embed d ∈ P.axis
  ee : (B i).n e = 0
  de : (B i).n d = 1
  ek : (B k).n e = 1
  dk : (B k).n d = 0

def wheel : Prop := ∀ i, ∃ e, Nonempty (P.Mount B i e) ∧ Nonempty (P.Mount B i (-e))

namespace Mount
variable {P B} {i : I} {e : L4} (M : P.Mount B i e)

include M in
theorem nonzero : e ≠ 0 := by
  intro h;subst e;have ht := M.ek;rw [map_zero] at ht;omega

include M in
theorem inside : embed e ∈ P.axis := by
  have h := P.diff M.hx'.1 M.hx.1
  simpa only [map_add,add_sub_cancel_left] using h

theorem coords {v : R4} (hv : v ∈ P.axis) :
    v = extend (B i).n v • embed M.d + extend (B M.k).n v • embed e := by
  let a := extend (B i).n v
  let w := v - a • embed M.d
  have hf : extend (B i).n (embed M.d) = 1 := by simp [extend_at,M.de]
  have hg : extend (B i).n (embed e) = 0 := by simp [extend_at,M.ee]
  have hh : extend (B i).n w = 0 := by simp [w,a,hf]
  obtain ⟨t,ht⟩ := P.line _ _ _ _ M.hd M.inside (P.axis.sub_mem hv (P.axis.smul_mem a M.hd))
    (hf.trans_ne one_ne_zero) (e_ne M.nonzero) hg hh
  have h' := congrArg (extend (B M.k).n) ht
  simp [extend_at,M.dk,M.ek] at h'
  rw [h',← ht];unfold a;abel

theorem eval (j : I) {v : R4} (hv : v ∈ P.axis) :
    extend (B j).n v = extend (B i).n v * (B j).n M.d + extend (B M.k).n v * (B j).n e := by
  conv => lhs; rw [M.coords hv]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,extend_at,extend_at]

theorem point (j : I) {y : L4} (hy : P.site y) :
    (B j).s y = (B j).s M.x + (B i).s y * (B j).n M.d + (B M.k).s y * (B j).n e := by
  have ht := M.eval j (P.diff hy M.hx.1)
  simp only [Row.diff_real,Row.at_int,M.tight,M.join,Int.cast_zero,sub_zero] at ht
  have h : (B j).s y - (B j).s M.x =
      (B i).s y * (B j).n M.d + (B M.k).s y * (B j).n e := by exact_mod_cast ht
  omega

theorem fixed {y : L4} (hy : P.site y) (h : (B i).s y = 0) (h' : (B M.k).s y = 0) :
    embed y = embed M.x := by
  have he := M.coords (P.diff hy M.hx.1)
  simp only [Row.diff_real,Row.at_int,M.tight,M.join,h,h',sub_self,zero_smul,add_zero] at he
  exact sub_eq_zero.mp he

end Mount
end Pad

end Oda.Concrete.Planar

