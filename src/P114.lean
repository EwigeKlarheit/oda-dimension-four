import P113

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable {a b u v c d p q m n : ℤ}

/- A single transverse coordinate is at most one on every selected
projection, even if a transfer along the edge multiplies the other one. -/
omit [Fintype I] in
theorem Simple.minor (D : Simple S i j h k t x) : S.sl j x≤1 ∨ S.sl h x≤1 := by
  rcases D with h|⟨_,g|g⟩
  · unfold Basic at h;omega
  · exact .inr (by have := g.2.1;omega)
  exact .inl (by have := g.2.1;omega)

theorem gap (ha : 0<a) (hb : b<0) (hc : c<0) (hd : d<0) : a*d-b*c< -1 := by
  have := mul_neg_of_pos_of_neg ha hd
  have := mul_pos_of_neg_of_neg hb hc
  omega

theorem aligned (ha : a<0) (hc : c≤ -2) (hd : d≤ -2)
    (he : -1≤a*d-b*c ∧ a*d-b*c≤1) : b<0 := by
  by_contra! bad
  have h := mul_le_mul_of_nonpos_left hd ha.le
  have l := mul_nonpos_of_nonneg_of_nonpos bad (show c≤0 by omega)
  linarith only [h,l,he.2,show a≤ -1 by omega]

theorem first (h : -1≤a*v-b*u ∧ a*v-b*u≤1)
    (ha : 0<a) (hb : b<0) (hc : c≤ -2) (hd : d≤ -2)
    (p : c=m*a+n*u) (q : d=m*b+n*v)
    (hm : 0≤m) (hn : 0≤n) (alt : m≤1 ∨ n≤1) : False := by
  have ns : 1<n := by
    by_contra! l
    have t := gap ha hb (show c<0 by omega) (show d<0 by omega)
    rw [p,q] at t
    linarith only [t,mul_le_mul_of_nonneg_left h.1 hn,l]
  have ms := alt.resolve_right ns.not_ge
  have un : u<0 := by
    by_contra! bad
    linarith only [p,hc,mul_nonneg hm ha.le,mul_nonneg hn bad]
  have vn : v<0 := by
    apply aligned un hc hd
    rw [p,q]
    constructor <;> linarith only [ms,mul_le_mul_of_nonneg_left h.1 hm,
      mul_le_mul_of_nonneg_left h.2 hm]
  exact h.1.not_gt (gap ha hb un vn)

theorem last (h : -1≤a*v-b*u ∧ a*v-b*u≤1)
    (ha : a≤ -2) (hb : b≤ -2) (hc : 0<c) (hd : d<0)
    (p : c=m*a+n*u) (q : d=m*b+n*v)
    (hm : 0≤m) (hn : 0≤n) (alt : m≤1 ∨ n≤1) : False := by
  have ns : 1<n := by
    by_contra! l
    have t := gap hc hd (show a<0 by omega) (show b<0 by omega)
    rw [p,q] at t
    linarith only [t,mul_le_mul_of_nonneg_left h.2 hn,l]
  have ms := alt.resolve_right ns.not_ge
  have up : 0<u := by
    by_contra! bad
    linarith only [p,hc,mul_nonpos_of_nonneg_of_nonpos hm (show a≤0 by omega),
      mul_nonpos_of_nonneg_of_nonpos hn bad]
  have vn : -v<0 := aligned (neg_neg_of_pos up) ha hb (by
    constructor <;> linarith only [h.1,h.2])
  have t := gap hc hd (neg_neg_of_pos up) vn
  rw [p,q] at t
  linarith only [ms,t,mul_le_mul_of_nonneg_left h.2 hm]

end Edge35

end Oda.Concrete.Smooth
