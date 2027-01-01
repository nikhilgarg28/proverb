# `Box` and `Vec` change the struct type of their contents in place with a map, over one trusted function for every Corp

- **Aliases:** —
- **Date (UTC):** 2027-01-01 18:56Z, 19:03Z
- **Rules or area:** `reprchange.inner`, `corp.convert` (proposed)
- **Source:** the owner, choosing "Yes, `reinterpret_inner(map)`" on the card "Add `Box` and `Vec` methods that change struct contents in place, with a field map?", and answering "Yes let's do the more general corp rule pleas e" to the proposal of one trusted function that changes the type of cells for any `Corp`, in place of one for `Heap`
- **Serves:** —
- **Recorded in:** RFC 0247
- **Audit:** `change_cells` of `std::heap` stops being trusted
