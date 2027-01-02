# Owned enum patterns (RFCs 0236 and 0238, accepted)

2027-01-01

- After a successful pattern, named locals end newest first. Ignored enum
  fields then drop in declaration order, including nested fields (`values.drop`).
- A failed pattern can rule out variants when checking whether an enum
  still needs explicit use. A failed guard alone cannot rule out its variant.
  An explicitly linear enum still requires use (`ops.pat.linear`).
