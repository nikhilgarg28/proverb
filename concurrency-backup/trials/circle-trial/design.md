# Circle check: the statement sits on the state, not on the permission (12-29)
- A Claim<K, I, G, i> names its state type G, and std's states already say exactly what is needed:
  Full<T> (Box): sole + still. Shared<T> (Atomic): shared + open. Owns<T> (Arc): shared + still. Waits<T> (Weak): bare.
- So Over/Sole/Still/Bare are traits of a state (supertrait State<S,I>), and K is a parameter of the trait: one proof per state about K's books and stake(state,i).
- A wrapper such as Grant or OwnPart needs no impl: ways pass through its parts to the claim.
- A Holding (no state) stays over every type, shared, open.
- 134 today: "unless the permission implements marker::Over": a trait on the permission has no way to tie its proof to the claim inside. That's the reason for the RFC.
- Fractions: Grant<T,a,f> isn't sole for each f. Give it a state type per case (Full / part), or leave it shared.
## Result (12-29)
- With `Sole` as a trait of the state (boxed_impl.prvb here), std checks once the core knows the bounds of a trait's own parameters.
- Statement: for each l and each rest valid beside the stake, `away(stake, l) || away(rest, l)`; `away` = owns nothing at l, and no deposit it may take owns anything there. (Written with `exists` it fails: P0907/P0300.)
- Core gap: TraitDecl.params have no bounds and Impl carries no evidence for them, so `trait Sub<K: Has>: Up<<K as Has>::S>` is refused at its impl (a.prvb). A runtime method with `<K as Has>::S` in its signature is refused with a misleading P0200 (types).
