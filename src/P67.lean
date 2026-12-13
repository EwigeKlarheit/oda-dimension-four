import P66

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

theorem tie (D : Wins A H w F x) (B : Wins A H w F y) :
    tip F (asTone H) (-(ray H w F x)) y=tip F (asTone H) (-(ray H w F x)) w := by
  have he := le_antisymm (D.2 _ B.1) (B.2 _ D.1)
  rw [←he]
  have hb : (0:ℝ)<count H w y := Int.cast_pos.mpr (sub_pos.mpr B.1.2)
  have eq : ray H w F y * (count H w y:ℝ)=F y-F w := div_mul_cancel₀ _ hb.ne'
  rw [tip_at,tip_at,asTone_at,asTone_at]
  simp only [count,Int.cast_sub] at eq
  linarith only [eq]

theorem Wins.top (M : Pit A H P Q w) (D : Wins A H w F x)
    (T : Tilt H P Q (tip F (asTone H) (-(ray H w F x)))) :
    Summit A (tip F (asTone H) (-(ray H w F x))) w := by
  obtain ⟨K,L,J,hk,hl,f⟩ := T
  refine ⟨M.base,?_⟩
  intro y hy
  rcases lt_trichotomy (H y) (H w) with e|e|e
  · exact (M.lower hy e D.1.1 D.1.2 (tie D D) K L J (.inl hk) hk.le hl.le f).le
  · obtain ⟨p,q,_⟩ := M.flat y hy e
    rw [f,f,e]
    exact add_le_add (add_le_add (mul_le_mul_of_nonpos_left (Int.cast_le.mpr p)
      (neg_nonpos.mpr hk.le)) (mul_le_mul_of_nonneg_left (Int.cast_le.mpr q) hl.le)) le_rfl
  have h' : (0:ℝ)<count H w y := Int.cast_pos.mpr (sub_pos.mpr e)
  have hi := (div_le_iff₀ h').mp (D.2 _ ⟨hy,e⟩)
  simp only [count,Int.cast_sub] at hi
  rw [tip_at,tip_at,asTone_at,asTone_at]
  linarith only [hi]

structure Swing (A : Set L4) (H P Q : L4 →+ ℤ) (w : L4) (F G : Tone) : Prop where
  pos : (upper A H w).Nonempty
  left : ∀x, Wins A H w F x → P x<P w
  right : ∀x, Wins A H w G x → P w<P x
  tilt : ∀ t∈Set.Ioo (0:ℝ) 1, ∀ l:ℝ, Tilt H P Q (tip (braid F G t) (asTone H) l)

theorem Swing.turn (M : Pit A H P Q w) (D : Swing A H P Q w F G) (h : A.Finite)
    (r : ℤ) (hr : P w-1≤r) (hr' : r≤P w) :
    ∃ W x y, Turn A H P Q w W ∧ x∈A ∧ W x=W w ∧ P x≤r ∧
      y∈A ∧ W y=W w ∧ r<P y := by
  obtain ⟨t,ht,x,y,hx,px,hy,py⟩ := critical (P:=P) (F:=F) (G:=G) h D.pos r
    (fun x hx=>by have := D.left _ hx;omega) (fun y hy=>hr'.trans_lt (D.right _ hy))
  have T := D.tilt t ht (-ray H w (braid F G t) x)
  have eqx := tie hx hx
  have eqy := tie hx hy
  refine ⟨_,x,y,⟨T,hx.top M T,⟨x,hx.1.1,hx.1.2,eqx,by omega⟩,
    ⟨y,hy.1.1,hy.1.2,eqy,by omega⟩,?_⟩,hx.1.1,eqx,px,hy.1.1,eqy,py⟩
  by_cases e : P x=P w
  · exact ⟨y,hy.1.1,hy.1.2,eqy,by omega⟩
  exact ⟨x,hx.1.1,hx.1.2,eqx,e⟩

end Ridge38

end Oda.Concrete.Smooth
