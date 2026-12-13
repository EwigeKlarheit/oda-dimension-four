import M56

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem relation {x y z a b c:ℤ} (e:x+y+z=0) (g:x*a+y*b+z*c=0)
    (hb:b<a) (hc:c<a): (y<0 ∧ 0<z) ∨ (z<0 ∧ 0<y) ∨ y=0 ∧ z=0:=by
  have h : y*(a-b)+z*(a-c)=0:=by linear_combination a*e-g
  have u:=sub_pos.mpr hb;have v:=sub_pos.mpr hc
  rcases lt_trichotomy y 0 with hy|hy|hy
  · left;refine ⟨hy,?_⟩
    exact pos_of_mul_pos_left (by have :=mul_neg_of_neg_of_pos hy u;omega : 0<z*(a-c)) v.le
  · right;right
    rw[hy,zero_mul,zero_add] at h
    exact ⟨hy,(mul_eq_zero.mp h).resolve_right v.ne'⟩
  right;left;refine ⟨?_,hy⟩
  by_contra! hz;have :=mul_nonneg hz v.le;have :=mul_pos hy u;omega

theorem Cloud.triangle (H:Cloud X) {c:α} (ab:a≠b) (bc:b≠c) (ac:a≠c)
    {x y z:ℤ} (e:x+y+z=0) (g:∀p:L4→+ℤ,x*p (X a)+y*p (X b)+z*p (X c)=0) :
    x=0∧y=0∧z=0:=by
  obtain ⟨p,hp⟩:=H.exposed a
  obtain ⟨q,hq⟩:=H.exposed b
  obtain ⟨r,hr⟩:=H.exposed c
  have :=relation e (g p) (hp b ab.symm) (hp c ac.symm)
  have :=relation (show y+x+z=0 by omega)
    (show y*q (X b)+x*q (X a)+z*q (X c)=0 by rw[add_comm (y*_ )];exact g q)
    (hq a ab) (hq c bc.symm)
  have :=relation (show z+x+y=0 by omega)
    (show z*r (X c)+x*r (X a)+y*r (X b)=0 by rw[add_assoc,add_comm];exact g r)
    (hr a ac) (hr b bc)
  omega

end Oda.Concrete.White

