import M66

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable {c d l:α} (A:S.Team z i B N T X) (M:S.Board v i j h k)
    (D:Block X n t a b c d) (hl:n (X l)=t+1)
include A M D hl
theorem label : White.IsLabel (fun a=>S.lift j h k (X a)) (S.readRow v j h k n t)
    ![a,b,c,l]:=by
  intro r;rw[M.read _ _ (A.hit _).fit.1]
  fin_cases r <;> simp [D.one,D.two,D.three,hl]

omit A M hl in
theorem pre_distinct (l:α) : White.Distinct ![a,b,c,l]:=⟨D.ab,D.bc,D.ac⟩

omit D hl in
theorem unlift {p q r s:α} (e:S.lift j h k (X p)+S.lift j h k (X q)=
      S.lift j h k (X r)+S.lift j h k (X s)) :
    X p+X q=X r+X s:=by
  have hr(u): S.row i (X u)=S.height i:=by
    have :=(A.hit u).fit.1;unfold sl at this;omega
  apply sub_eq_zero.mp
  apply M.inject (by rw[map_sub,map_add,map_add,hr,hr,hr,hr,sub_self])
  rw[show X p+X q-(X r+X s)=(X p-X r)+(X q-X s) by abel,map_add,←tilt_sub,←tilt_sub]
  exact sub_add_sub_comm _ _ _ _ |>.trans (sub_eq_zero.mpr e)

theorem shape [Fintype α] (h₀:Fintype.card α=8) :
    ∃a b c d,Block X n t a b c d ∧ X a+X d=X b+X c:=by
  have H:=A.cloud h₀ M
  have h₁:=A.label M D hl
  have h₂:=pre_distinct D l
  have h₃:S.readRow v j h k n t (S.lift j h k (X d))=0:=by
    rw[M.read _ _ (A.hit d).fit.1,D.four,sub_self]
  have h₄ (r:Fin 4)(e:r≠3):d≠![a,b,c,l] r:=by
    fin_cases r
    · exact D.ad.symm
    · exact D.bd.symm
    · exact D.cd.symm
    exact (e rfl).elim
  rcases H.parallelogram h₁ h₂ h₃ h₄ with w|w|w
  · exact ⟨a,b,c,d,D,A.unlift M (p:=a) (q:=d) (r:=b) (s:=c) w⟩
  · exact ⟨b,a,c,d,D.left,A.unlift M (p:=b) (q:=d) (r:=a) (s:=c) w⟩
  exact ⟨c,a,b,d,D.right.diag,A.unlift M (p:=c) (q:=d) (r:=a) (s:=b) w⟩

end Team

end Oda.Concrete.Smooth

