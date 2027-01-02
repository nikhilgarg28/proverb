# Write the model or snapshot receiver on a logic fn unless Self is known to be logical

- **Aliases:** —
- **Date (UTC):** 2027-01-01 19:20Z
- **Rules or area:** `logic.fn.signature`, `logic.method.lookup`
- **Source:** Nikhil in the Proverb project [thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAH9XP2TPwCPQdsRMt55LgPM5), 2027-01-01 19:20Z, “Yes, agree with putting this in 246 instead of rejection rule”.
- **Serves:** —
- **Recorded in:** [issue logic-method-order](../../issues/logic-method-order.md), F. RFC 0246, accepted 2027-01-01.
- **Audit:** Revises [RFC 0080 D22](../rfcs/0080-permissions-as-structs.md) and [RFC 0218](../rfcs/0218-a-name-in-logic-is-its-model.md) on bare `self`. The choice concerns declarations. See [G2](logic-method-order.md) for lookup inside the method.
