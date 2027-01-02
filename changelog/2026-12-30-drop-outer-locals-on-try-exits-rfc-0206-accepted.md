# Drop outer locals on try exits (RFC 0206, accepted)

2026-12-30

- A reaching `try` exit drops a retained outer local when another exit
  consumed it and the ordinary join permits the drop (`ops.try.join`).
