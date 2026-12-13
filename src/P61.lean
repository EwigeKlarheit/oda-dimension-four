import P60

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

namespace Drop
variable {u y' : V} {e r s : L4} (T : Drop S i j g h k v u y' w H c d)
include T
variable {a b : I} (M : Pit (S.deck i 1) H P Q w)
    (W : Turn (S.deck i 1) H P Q w F) (L : Shore S i j a b v w F)
    (U : S.Triad i H e r s P Q)

theorem project (hx : x∈S.deck i 1) (hj : S.sl j x=0) :
    ∃ n m:ℤ, 0≤n ∧ 0≤m ∧ 0≤c*n+d*m ∧
      n*P (S.step v h)+m*P (S.step v k)=count P w x := by
  have nn := (S.sl_iff _).mp hx.1
  have g := nn g
  rw [T.tri.plane,hx.2,hj,sub_self,sub_zero,zero_add] at g
  refine ⟨_,_,nn h,nn k,g,?_⟩
  rw [T.eval P hx,hj,zero_mul,zero_add]

include M W L U
theorem no_jump (hx : x∈S.deck i 1) (hxj : S.sl j x=0) (hp : P x<P w)
    (hy : y∈S.deck i 1) (hyj : S.sl j y=0) (hq : P w<P y) : False := by
  have hd := T.tri.swap.gain
  have hl := (L.slopes W (.inr rfl) U).2
  have hh : S.row j r<H (S.step v h) := by
    have h := T.tall M W L U (n:=0)
      (T.tri.one_cost (by decide) (by decide) (by have := T.big;omega)) (dvd_zero _)
    simpa only [zero_mul,add_zero] using h
  have hk (e : 0≤d) : 0<H (S.step v k) := by
    obtain ⟨z,hz,hi,hj,hk,hh⟩ := T.tri.swap.one_cost (t:=1) (s:=0) (by decide)
      (by decide) (by omega)
    have he := high W L (y:=z) ⟨hz,hi⟩ hj (by rintro rfl;rw [T.zero.2.2] at hk;contradiction) M
    have eq := T.eval H (x:=z) ⟨hz,hi⟩
    rw [hj,hh,hk,one_mul,zero_mul,zero_mul] at eq
    unfold count at eq
    omega
  have hb (e : d= -1) : S.row j r<H (S.step v h)+c*H (S.step v k) := by
    have eq (x) : S.sl g x=1-S.sl i x-S.sl k x+c*S.sl h x+(-1)*S.sl j x := by
      rw [T.tri.plane,e];ring
    obtain ⟨u,w',N⟩ := T.tri.base.swap.rotate.recover_triangle (g:=g) eq
    obtain ⟨z,hz,hi,hk,hh,hj⟩ := N.one_cost (t:=1) (s:=c) (by decide)
      (by have := T.big;omega) le_rfl
    exact T.tall M W L U ⟨z,hz,hi,hj,hh,hk⟩ dvd_rfl
  obtain ⟨m,n,hm,hn,hs,he⟩ := T.project (P:=P) hx hxj
  obtain ⟨m',n',hm',hn',hs',he'⟩ := T.project (P:=P) hy hyj
  have neg := he.trans_lt (show count P w x<0 from sub_neg.mpr hp)
  have pos := (show 0<count P w y from sub_pos.mpr hq).trans_eq he'.symm
  rcases split_sign ⟨_,_,hm,hn,hs,neg⟩ ⟨_,_,hm',hn',hs',pos⟩ with E|E
  · exact jump_index hl hh hd hk hb (T.index U) E.1 E.2.1 E.2.2
  exact jump_index (p:= -P (S.step v h)) (q:= -P (S.step v k)) hl hh hd hk hb
    (by rw [mul_neg,mul_neg,neg_sub_neg,←neg_sub];exact neg_dvd.mpr (T.index U))
    (neg_neg_of_pos E.1) (neg_pos.mpr E.2.1) (by intro h;linarith only [E.2.2 h])

end Drop

end Ridge38

end Oda.Concrete.Smooth
