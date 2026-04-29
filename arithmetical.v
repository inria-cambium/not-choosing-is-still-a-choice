Local Set Implicit Arguments.
Local Unset Strict Implicit.

(* Omniscient axiom of unique choice implies LEM under PI *)

Definition OAUC_on X Y :=
  forall R : X -> Y -> Prop, exists f, (forall x, exists! y, R x y) -> forall x, R x (f x).

Definition OAUC :=
  forall X Y (y0 : Y), OAUC_on X Y.

Definition PI :=
  forall P (H H' : P), H = H'.

Lemma OAUC_LEM (P : Prop) :
  PI -> OAUC -> P \/ ~ P.
Proof.
  intros pi oauc.
  destruct (oauc unit (sum unit (P \/ ~ P)) (inl tt) (fun _ x => if x then False else True)) as [f Hf].
  destruct (f tt) eqn: He.
  - right. intros p. replace False with (if f tt then False else True) by now rewrite He.
    apply Hf. intros _. exists (inr (or_introl p)). split; trivial.
  - apply o.
Qed.

(* Acc *)

Lemma choices X (r : X -> nat -> bool) :
  (forall x, exists n, r x n = true) -> exists f, forall x, r x (f x) = true.
Proof.
  intros Hr. unshelve eexists.
  - intros x. pose (R n n' := r x n' = false /\ n = S n').
    assert (H1 : forall n, r x n = true -> Acc R n).
    { intros n Hn. constructor. firstorder congruence. }
    assert (H2 : forall n, Acc R n -> Acc R 0).
    { induction n; trivial. intros H. apply IHn. constructor. now intros y [Hy ->]. }
    assert (H3 : forall n, Acc R n -> { n | r x n = true }).
    { intros n. induction 1. destruct (r x x0) eqn : He; try now exists x0.
      apply (H0 (S x0)). split; trivial. }
    refine (proj1_sig (H3 _ _)).
    destruct (Hr x) as [n Hn]. apply (H2 n), H1. apply Hn.
  - intros x. apply proj2_sig.
Qed.