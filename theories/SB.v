From Stdlib Require Import Lia List PeanoNat.
(* Require Import Classical. *)
Set Implicit Arguments.

Definition SLEM :=
  forall P : Prop, P + ~ P.

Definition LEM :=
  forall P : Prop, P \/ ~ P.

Definition AUC X Y :=
  forall R : X -> Y -> Prop, (forall x, exists y, R x y) -> exists f, forall x, R x (f x).

Definition OS :=
  forall P Q, P \/ Q -> P + Q.



Set Universe Polymorphism.

Section Prelims.

  (* complement and image of classes *)

  Variable A B : Type.
  Variable f : A -> B.

  Implicit Type p q : A -> Prop.

  Definition comp p :=
    fun a : A => ~ p a.

  Definition image p :=
    fun b : B => exists a, f a = b /\ p a.

  Definition sub p q :=
    forall a, p a -> q a.

End Prelims.


Section SB.

  (* assume two types and mutual injections *)
  
  Variable A B : Type.
  Variable f : A -> B.
  Variable g : B -> A.

  Hypothesis FI : forall a a', f a = f a' -> a = a'.
  Hypothesis GI : forall b b', g b = g b' -> b = b'.

  (* define a function F giving one complemented zig-zag through f and g *)

  Definition F p :=
    image g (comp (image f (comp p))).

  (* F is monotone *)

  Lemma F_mon p q :
    sub p q -> sub (F p) (F q).
  Proof.
    intros H a [b[<- HB]]. exists b. split; trivial.
    intros [a[<- HA]]. apply HB. exists a. split; trivial.
    intros H'. apply HA. now apply H.
  Qed.

  (* hence F has a fixed point X *)

  Definition X :=
    fun a => exists p, sub p (F p) /\ p a.

  Definition X_sub p :
    sub p (F p) -> sub p X.
  Proof.
    intros H a HA. now exists p.
  Qed.

  Lemma FX1 :
    sub X (F X).
  Proof.
    intros a [p[H1 H2]]. apply (@F_mon p).
    - now apply X_sub.
    - now apply H1.
  Qed.

  Lemma FX2 :
    sub (F X) X.
  Proof.
    apply X_sub, F_mon, FX1.
  Qed.

  (* X yields a partitioning such that f and g on the parts form a bijection R *)

  Variable classic: forall P, P \/ ~ P.

  Definition R a b :=
    ~ X a /\ b = f a \/ X a /\ a = g b.

  Fact R_tot :
    forall a, exists b, R a b.
  Proof.
    intros a. destruct (classic (X a)) as [H|H].
    - destruct (FX1 H) as [b[HB _]]. exists b. now right.
    - exists (f a). now left.
  Qed.

  Fact R_sur :
    forall b, exists a, R a b.
  Proof.
    intros b. destruct (classic ((image f (comp X)) b)) as [H|H].
    - destruct H as [a[H1 H2]]. exists a. now left.
    - exists (g b). right. split; trivial. apply FX2. now exists b.
  Qed.

  Fact R_fun a b b' :
    R a b -> R a b' -> b = b'.
  Proof.
    intros [[H1 H2]|[H1 H2]] [[H3 H4]|[H3 H4]]; subst; try tauto. now apply GI.
  Qed.

  Fact R_inj a a' b :
    R a b -> R a' b -> a = a'.
  Proof.
    intros [[H1 H2]|[H1 H2]] [[H3 H4]|[H3 H4]]; subst.
    - now apply FI.
    - exfalso. apply FX1 in H3 as [b[B1 B2]].
      apply B2. exists a. split; trivial. now apply GI.
    - exfalso. apply FX1 in H1 as [b[B1 B2]].
      apply B2. exists a'. split; trivial. now apply GI.
    - reflexivity.
  Qed.

End SB.

Section Enum.

  Variable p : nat -> Prop.
  Hypothesis HP : forall n (H H' : p n), H = H'.
  
  Definition codom :=
    sum { n & { k | n = 2*k /\ p k } } { n & { k | n = 2*k+1 } }.

  Definition f : nat -> codom.
    intros k. right. exists (2*k+1), k. reflexivity.
  Defined.

  Definition g : codom -> nat.
    intros [[n _]|[n _]]; exact n.
  Defined.

  Lemma f_inj x y :
    f x = f y -> x = y.
  Proof.
    intros [=]. assumption.
  Qed.

  Lemma nat_UIP (a b : nat) :
    forall (H1 H2 : a = b), H1 = H2.
  Proof.
    intros [] H. now rewrite Eqdep_dec.UIP_refl_nat.
  Qed.

  Lemma g_inj x y :
    g x = g y -> x = y.
  Proof.
    intros HG. destruct x as [[n[k H]]|[n[k H]]], y as [[n'[k' H']]|[n'[k' H']]]; cbn in *; subst.
    - assert (k = k') as -> by lia. destruct H, H'.
      repeat f_equal. apply nat_UIP. apply HP.
    - exfalso. lia.
    - exfalso. lia.
    - assert (H : k = k') by lia. destruct H. reflexivity.
  Qed.

  Variable h : nat -> codom.
  Hypothesis H : forall x, exists n, x = h n.

  Variable x0 : nat.
  Hypothesis H0 : p x0.

  Definition h' n : nat :=
    match h n with 
    | inl a => proj1_sig (projT2 a)
    | inr a => x0
    end.

  Lemma countable n :
    p n <-> exists k, n = h' k.
  Proof.
    split.
    - intros Hn. destruct (H (inl (existT _ (2*n) (exist _ n (conj eq_refl Hn))))) as [k Hk].
      exists k. unfold h'. rewrite <- Hk. cbn. reflexivity.
    - intros [k Hk]. unfold h' in Hk. destruct (h k) as [[n'[k' Hn]]|[n'[k' Hn]]]; cbn in *.
      + subst. apply Hn.
      + subst. apply H0.
  Qed.

End Enum.

(* An omniscient set *)

From Stdlib Require Import List.

Section assume_FE.

Variable FE :
  forall X Y : Type, forall (f g : forall x : X, Y), (forall x, f x = g x) -> f = g.
Variable PI : forall P : Prop, forall h1 h2 : P, h1 = h2.

Definition N__w := { f : nat -> bool | forall k l, k <= l -> f l = true -> f k = true }.

Definition sequence (alpha : N__w) := proj1_sig alpha.
Coercion sequence : N__w >-> Funclass.

Lemma false_N__w (alpha : N__w) k l :
  k <= l -> alpha k = false -> alpha l = false.
Proof.
  destruct alpha as [f Hf]; cbn. intros H1 H2.
  destruct (f l) eqn : H; trivial.
  exfalso. eapply Hf in H; eauto. congruence.
Qed.

Definition omega : N__w.
Proof.
  exists (fun k => true). reflexivity.
Defined.

Lemma encode (n : nat) : N__w.
Proof.
  exists (fun k => Nat.ltb k n).
  intros k l. rewrite !Nat.ltb_lt. lia.
Defined.

Fixpoint encodes n : list N__w :=
  match n with 
  | 0 => (encode 0) :: nil
  | S n => encode (S n) :: encodes n
  end.

Lemma encodes_incl n k :
  n <= k -> incl (encodes n) (encodes k).
Proof.
  induction 1; cbn; now intuition.
Qed.

Lemma encodes_in alpha k :
  In alpha (encodes k) -> exists n, alpha = encode n /\ n <= k.
Proof.
  induction k; cbn; intuition eauto.
  destruct H as [n[H1 H2]]. exists n.
  split; trivial. now constructor.
Qed.

Definition epsilon (P : N__w -> bool) : N__w.
Proof.
  exists (fun n => forallb P (encodes n)).
  intros k l. rewrite !forallb_forall. intuition.
  apply H0. now apply (encodes_incl H).
Defined.

Lemma bool_UIP (a b : bool) :
  forall (H1 H2 : a = b), H1 = H2.
Proof.
  intros [] H. now rewrite Eqdep_dec.UIP_refl_bool.
Qed.

Lemma ext_N__w (alpha beta : N__w) :
  (forall n, alpha n = beta n) -> alpha = beta.
Proof.
  destruct alpha as [f Hf], beta as [g Hg]; cbn.
  intros H. apply FE in H as <-. f_equal.
  apply PI.
(*   apply pi. intros n. apply FE. intros k. *)
(*   apply FE. intros H1. apply FE. intros H2. *)
(*   apply bool_UIP. *)
(* Qed. *)
Qed.

Lemma is_encode (alpha : N__w) n :
  (forall k, k < n -> alpha k = true) -> alpha n = false -> alpha = encode n.
Proof.
  intros H1 H2. apply ext_N__w.
  intros k. unfold encode; cbn -[Nat.ltb].
  destruct (Nat.ltb k n) eqn : H.
  - apply Nat.ltb_lt in H. now rewrite H1.
  - apply Nat.ltb_nlt in H.
    apply (@false_N__w _ n); trivial. lia.
Qed.

Lemma is_omega (alpha : N__w) :
  (forall k, alpha k = true) -> alpha = omega.
Proof.
  intros H. apply ext_N__w. intros n. now rewrite H.
Qed.

Lemma forall_partition P :
  P omega = true -> (forall n, P (encode n) = true) -> forall alpha, P alpha = true.
Proof.
  intros H1 H2 alpha. destruct (P alpha) eqn : HA; trivial.
  exfalso. assert (forall n, alpha n = true).
  - intros n. induction (Wf_nat.lt_wf n) as [n _ IH].
    destruct (alpha n) eqn : HN; trivial.
    exfalso. rewrite (is_encode _ IH HN) in HA.
    rewrite H2 in HA. discriminate.
  - rewrite (is_omega _ H) in HA.
    rewrite H1 in HA. discriminate.
Qed.

Lemma epsilon_omniscient' P :
  P (epsilon P) = true -> forall n, P (encode n) = true.
Proof.
  intros H n. induction n as [n IH] using Wf_nat.lt_wf_ind.
  destruct (P (encode n)) eqn : Hn; trivial. exfalso.
  enough (epsilon P = encode n) by congruence. apply is_encode.
  - intros k Hk. unfold epsilon; cbn. apply forallb_forall.
    intros alpha [l [-> Hl]] % encodes_in. apply IH. lia.
  - unfold epsilon; cbn. destruct (forallb P (encodes n)) eqn : H'; trivial.
    exfalso. rewrite forallb_forall in H'. rewrite H' in Hn.
    + discriminate.
    + destruct n; cbn; tauto.
Qed.

Lemma epsilon_omega P :
  P (epsilon P) = true -> epsilon P = omega.
Proof.
  intros H. apply is_omega. intros k. cbn. apply forallb_forall.
  intros alpha [n [-> _]] % encodes_in. now apply epsilon_omniscient'.
Qed.

Lemma epsilon_omniscient P :
  P (epsilon P) = true -> forall alpha, P alpha = true.
Proof.
  intros H. apply forall_partition.
  - now rewrite epsilon_omega in H.
  - now apply epsilon_omniscient'.
Qed.

Theorem omniscient_N__w (P : N__w -> bool) :
  { alpha | P alpha = false} + forall alpha, P alpha = true.
Proof.
  destruct (P (epsilon P)) eqn : H.
  - right. now apply epsilon_omniscient.
  - left. now exists (epsilon P).
Qed. 



(* Formulations of Cantor-Bernstein *)

Definition inj X Y (f : X -> Y) :=
  forall x x', f x = f x' -> x = x'.

Definition sur X Y (f : X -> Y) :=
  forall y, exists x, f x = y.

Definition SBE :=
  forall X Y (f : X -> Y) (g : Y -> X), inj f -> inj g -> exists h : X -> Y, inj h /\ sur h.

Definition SBS :=
  forall X Y (f : X -> Y) (g : Y -> X), inj f -> inj g -> { h : X -> Y | inj h /\ sur h }.

Definition XM :=
  forall P, P \/ ~ P.

Definition pure (X : Type) :=
    forall x y : X, x = y.

Definition PXM :=
  forall P : Prop, pure P -> P \/ ~ P.

Definition PSXM :=
  forall X, pure X -> X + (X -> False).



Section PureXM.

  Variable X : Type.
  Hypothesis XP : pure X.

  Definition XN__w :=
    (X + N__w)%type.

  Definition inj1 : N__w -> XN__w := inr.

  Definition zero_N__w : N__w.
  Proof.
    exists (fun _ => false). congruence.
  Defined.

  Definition succ_N__w (alpha : N__w) : N__w.
  Proof.
    exists (fun n => match n with 0 => true | S n => alpha n end).
    intros [|k] [|l]; trivial. lia.
    intros H. apply (proj2_sig alpha). lia.
  Defined.

  Lemma zero_succ alpha :
    zero_N__w <> succ_N__w alpha.
  Proof.
    intros H. enough (true = false) by discriminate.
    change (true = zero_N__w 0). rewrite H. reflexivity.
  Qed.

  Lemma succ_inj alpha beta :
    succ_N__w alpha = succ_N__w beta -> alpha = beta.
  Proof.
    intros H. apply ext_N__w. intros n.
    change (alpha n = succ_N__w beta (S n)). now rewrite <- H.
  Qed. 
  
  Definition inj2 : XN__w -> N__w :=
    fun x => match x with inl x => zero_N__w | inr alpha => succ_N__w alpha end.

  Lemma inj_inj1 :
    inj inj1.
  Proof.
    intros alpha beta. unfold inj1. congruence.
  Qed.

  Lemma inj_inj2 :
    inj inj2.
  Proof.
    unfold inj2. intros [x|alpha] [y|beta]; intros H.
    - f_equal. apply XP.
    - now apply zero_succ in H.
    - symmetry in H. now apply zero_succ in H.
    - f_equal. now apply succ_inj.
  Qed.

  Variable h : N__w -> XN__w.
  Hypothesis HH : sur h.

  Lemma X_dec :
    X + (X -> False).
  Proof.
    destruct (omniscient_N__w (fun alpha => if (h alpha) then false else true)) as [[alpha H]|H].
    - left. destruct (h alpha); trivial. discriminate.
    - right. intros x. destruct (HH (inl x)) as [alpha Ha].
      specialize (H alpha). rewrite Ha in H. discriminate.
  Qed.

End PureXM.

Theorem SBE_PXM :
  SBE -> PXM.
Proof.
  intros H P HP.
  destruct (H _ _ (inj1 P) (@inj2 P)) as [h [_ HH]].
  - apply inj_inj1.
  - now apply inj_inj2.
  - destruct (X_dec HH); tauto.
Qed.

Theorem SBS_PSXM :
  SBS -> PSXM.
Proof.
  intros H P HP.
  destruct (H _ _ (inj1 P) (@inj2 P)) as [h [_ HH]].
  - apply inj_inj1.
  - now apply inj_inj2.
  - destruct (X_dec HH); tauto.
Qed.

Section PureDec.

  Variable F : nat -> Type.
  Hypothesis FP : forall n, pure (F n).

  Let X := sum (sigT F) N__w.

  Let inj1 : N__w -> X := inr.

  Let inj_inj1 :
    inj inj1.
  Proof.
    intros alpha beta. unfold inj1. congruence.
  Qed.

  Fixpoint smallest (L : list bool) : option nat :=
    match L with
    | nil => None
    | false :: L => (Some 0)
    | true :: L => match smallest L with Some n => Some (S n) | _ => None end
    end.

  Lemma smallest_prefix L L' k :
    smallest L = Some k -> smallest (L ++ L') = Some k.
  Proof.
    induction L in k |- *; cbn; try discriminate. destruct a; try congruence.
    destruct smallest eqn: He; try discriminate. intros H.
    destruct k; try discriminate. rewrite (IHL k); congruence.
  Qed.

  Lemma smallest_mono k l n (alpha : nat -> bool) :
    k <= l -> smallest (map alpha (seq 0 k)) = Some n -> smallest (map alpha (seq 0 l)) = Some n.
  Proof.
    intros H. assert (exists i, l = k + i) as [i ->].
    - induction H; try now exists 0. destruct IHle. exists (S x). lia.
    - rewrite seq_app, map_app. apply smallest_prefix.
  Qed.

  Definition double_N__w (alpha : N__w) : N__w.
  Proof.
    exists (fun n => match smallest (map alpha (seq 0 n)) with None => true | Some k => encode (2 * k) n end).
    intros k l H. destruct (smallest (map alpha (seq 0 k))) eqn: H1; try congruence.
    destruct (smallest (map alpha (seq 0 l))) eqn: H2.
    - rewrite (smallest_mono _ H H1) in H2. injection H2. intros <-. now apply (proj2_sig (encode (2 * n))).
    - rewrite (smallest_mono _ H H1) in H2. discriminate.
  Defined.

  Let inj2 : X -> N__w :=
    fun x => match x with inl (existT _ n x) => encode (2 * n + 1) | inr alpha => double_N__w alpha end.

  Opaque Nat.ltb.

  Lemma encode_inj n m :
    encode n = encode m -> n = m.
  Proof.
    intros He. assert (n = m \/ n <> m) as [H|H] by lia; trivial.
    exfalso. enough (true = false) by discriminate. assert (n < m \/ m < n) as [H'|H'] by lia.
    - replace true with (encode m n).
      + rewrite <- He. cbn. apply Nat.ltb_irrefl.
      + cbn. now apply Nat.ltb_lt.
    - replace true with (encode n m).
      + rewrite He. cbn. apply Nat.ltb_irrefl.
      + cbn. now apply Nat.ltb_lt.
  Qed.

  Lemma smallest_some L :
    In false L -> exists k, smallest L = Some k /\ k < length L.
  Proof.
    induction L; cbn; try tauto. intros [->|[k[-> H]] % IHL].
    - exists 0. split; trivial. lia.
    - destruct a; cbn.
      + exists (S k). split; trivial. lia.
      + exists 0. split; trivial. lia.
  Qed.

  Lemma smallest_none L :
    ~ In false L -> smallest L = None.
  Proof.
  Admitted.

  Lemma smallest_spec L :
    (exists k, smallest L = Some k /\ k < length L) \/ (smallest L = None /\ ~ In false L).
  Proof.
  Admitted.

  Lemma smallest_encode alpha n k :
    smallest (map alpha (seq 0 n)) = Some k -> alpha = encode k.
  Proof.
  Admitted.

  Lemma double_equiv alpha n :
    double_N__w alpha (2 * n) = alpha n.
  Proof.
    cbn. destruct (alpha n) eqn: HA.
    - destruct smallest eqn: H; trivial.
      apply smallest_encode in H. rewrite H in HA. apply Nat.ltb_lt. apply Nat.ltb_lt in HA. lia.
    - 

  Admitted.


  Lemma double_inj alpha beta :
    double_N__w alpha = double_N__w beta -> alpha = beta.
  Proof.
    intros H. apply ext_N__w. intros n.
    now rewrite <- double_equiv, H, double_equiv.
  Qed.

  Lemma double_double alpha n :
    double_N__w alpha (2 * n) = double_N__w alpha (2 * n + 1).
  Proof.
    cbn.
  Admitted.

  Lemma encode_double n alpha :
    encode (2 * n + 1) <> double_N__w alpha.
  Proof.
    intros H.
    enough (true = false) by discriminate.
    replace true with (encode (2 * n + 1) (2 * n)).
    - rewrite H, double_double, <- H. apply Nat.ltb_nlt. lia.
    - apply Nat.ltb_lt. lia.
  Qed.

  Let inj_inj2 :
    inj inj2.
  Proof.
    unfold inj2. intros [[n x]|alpha] [[m y]|beta]; intros H.
    - repeat f_equal. assert (n = m) as ->.
      + apply encode_inj in H. lia.
      + f_equal. apply FP.
    - now apply encode_double in H.
    - symmetry in H. now apply encode_double in H.
    - f_equal. now apply double_inj.
  Qed.

  Variable h : N__w -> X.
  Hypothesis HH : sur h.

  Lemma sig_dec :
    (sigT F) + ((sigT F) -> False).
  Proof.
    destruct (omniscient_N__w (fun alpha => if (h alpha) then false else true)) as [[alpha H]|H].
    - left. destruct (h alpha); trivial. discriminate.
    - right. intros x. destruct (HH (inl x)) as [alpha Ha].
      specialize (H alpha). rewrite Ha in H. discriminate.
  Qed.

  Lemma each_dec n :
    F n + (F n -> False).
  Proof.
    destruct (omniscient_N__w (fun alpha => match h alpha with inl (existT _ m x) => negb (PeanoNat.Nat.eqb n m) | _ => true end)) as [[alpha H]|H].
    - left. destruct (h alpha) as [[m x] | _]; try discriminate.
      destruct Nat.eqb eqn: He; try discriminate.
      apply Nat.eqb_eq in He as ->. apply x.      
    - right. intros x. destruct (HH (inl (existT _ n x))) as [alpha Ha].
      specialize (H alpha). rewrite Ha, Nat.eqb_refl in H. discriminate.
  Qed.

End PureDec.

End assume_FE.


  

 

  
  


  
  
    
