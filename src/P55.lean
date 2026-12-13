import P54

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

theorem board_min (hi : S.level i v=0) (H : L4 →+ ℤ) :
    ∃ j h k, S.Board v i j h k ∧ H (S.step v j)≤H (S.step v h) ∧
      H (S.step v j)≤H (S.step v k) := by
  obtain ⟨j,h,k,M⟩ := single_board hi
  rcases le_total (H (S.step v j)) (H (S.step v h)) with e|e
  · rcases le_total (H (S.step v j)) (H (S.step v k)) with f|f
    · exact ⟨_,_,_,M,e,f⟩
    exact ⟨_,_,_,M.rotate.rotate,f,f.trans e⟩
  rcases le_total (H (S.step v h)) (H (S.step v k)) with f|f
  · exact ⟨_,_,_,M.rotate,f,e⟩
  exact ⟨_,_,_,M.rotate.rotate,f.trans e,f⟩

theorem transfer (B : S.Board v i j h k)
    (a : H (S.step v j)≤H (S.step v h)) (b : H (S.step v j)≤H (S.step v k))
    (ht : t=0 ∨ t=1) (hw : S.sl i w=t)
    (hz : ∀ l, S.level l v=0 → i≠l → S.sl l w=0)
    (hx : x∈S.deck i t) (hl : H x<H w)
    (small : ∀ y∈S.deck i t, H y<H w → 1<S.sl j y ∨ 1<S.sl h y ∨ 1<S.sl k y) :
    t=1 ∧ ∃ g c d, ∃ (u y:V), S.Triangle v u y i j g h k 1 c d ∧
      (c*H (S.step v j)+H (S.step v h)<0 ∨ d*H (S.step v j)+H (S.step v k)<0) := by
  have ev (y) (hy : y∈S.deck i t) :
      H y-H w=S.sl j y*H (S.step v j)+S.sl h y*H (S.step v h)+S.sl k y*H (S.step v k) := by
    have d := B.loss H y
    have e := B.loss H w
    rw [hz _ B.j0 B.ij,hz _ B.h0 B.ih,hz _ B.k0 B.ik,hw] at e
    rw [hy.2] at d
    unfold speed at d e
    linear_combination e-d
  have nn := (S.sl_iff _).mp hx.1
  have hj : H (S.step v j)<0 := by
    by_contra! ge
    linarith only [hl,ev _ hx,mul_nonneg (nn j) ge,mul_nonneg (nn h) (ge.trans a),
      mul_nonneg (nn k) (ge.trans b)]
  have miss : ¬S.Pos i j h k t 1 0 0 := by
    rintro ⟨y,hy,hi,hj',hh,hk⟩
    have hm : y∈S.deck i t := ⟨hy,hi⟩
    have e := ev _ hm
    rw [hj',hh,hk,one_mul,zero_mul,zero_mul] at e
    have h := small _ hm (by omega)
    omega
  have ht' : t=1 := ht.resolve_left (fun e=>miss (e.symm ▸ B.switch.unit.switch))
  subst ht'
  obtain ⟨g,c,d,u,y,T⟩ := B.triangle_of_missing miss
  refine ⟨rfl,g,c,d,u,y,T,?_⟩
  by_contra! bad
  have z := T.bound (t:=1) (s:=S.sl j x) (a:=S.sl h x) (b:=S.sl k x)
    ⟨x,hx.1,hx.2,rfl,rfl,rfl⟩
  linarith only [hl,ev _ hx,mul_nonpos_of_nonneg_of_nonpos z hj.le,
    mul_nonneg (nn h) bad.1,mul_nonneg (nn k) bad.2]

end Ridge38

end Oda.Concrete.Smooth
