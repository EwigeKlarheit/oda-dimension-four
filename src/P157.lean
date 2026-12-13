import P156

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge36
open Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable {a b u v c d p q m n : ℤ}

theorem first (h : -1≤a*v-b*u ∧ a*v-b*u≤1)
    (ha : 0<a) (hb : b<0) (hc : c<0) (hd : d<0)
    (p : c=m*a+n*u) (q : d=m*b+n*v)
    (hm : 0≤m) (hn : 0≤n) (alt : m≤1 ∨ n≤1) : b= -1 ∧ d= -1 := by
  have ns : 1<n := by
    by_contra! l
    have t := gap ha hb hc hd
    rw [p,q] at t
    linarith only [t,mul_le_mul_of_nonneg_left h.1 hn,l]
  have ms := alt.resolve_right ns.not_ge
  have un : u<0 := by
    by_contra! bad
    linarith only [p,hc,mul_nonneg hm ha.le,mul_nonneg hn bad]
  have vn : 0≤v := le_of_not_gt (fun h' => h.1.not_gt (gap ha hb un h'))
  have bound : u*d-v*c≤1 := by
    rw [p,q]
    linarith only [ms,mul_le_mul_of_nonneg_left h.1 hm]
  have h₁ := mul_le_mul_of_nonneg_left (show c≤ -1 by omega) vn
  have h₂ := mul_le_mul_of_nonpos_right (show u≤ -1 by omega) hd.le
  have de : d= -1 := by linarith only [bound,h₁,h₂,vn,show d≤ -1 by omega]
  have ve : v=0 := by linarith only [bound,h₁,h₂,vn,de]
  rw [ve,mul_zero,add_zero] at q
  have me : m=1 := by
    by_contra e;rw [show m=0 by omega,zero_mul] at q;omega
  rw [me,one_mul] at q
  exact ⟨q.symm.trans de,de⟩

theorem last (h : -1≤a*v-b*u ∧ a*v-b*u≤1)
    (ha : a<0) (hb : b<0) (hc : 0<c) (hd : d<0)
    (p : c=m*a+n*u) (q : d=m*b+n*v)
    (hm : 0≤m) (hn : 0≤n) (alt : m≤1 ∨ n≤1) : b= -1 ∧ d= -1 :=
  first (u:= -u) (by constructor <;> linarith only [h.1,h.2]) (neg_pos.mpr ha) hb
    (neg_neg_of_pos hc) hd (by linarith only [p]) q hm hn alt

end Edge36

end Oda.Concrete.Smooth
