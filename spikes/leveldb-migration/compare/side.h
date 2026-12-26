#include <cstdint>
#include <string>
#include <vector>

#define DECLARE(side)                                                        \
  namespace side {                                                           \
  void Numbers(const std::string& in, std::string* out);                     \
  void Keys(const std::string& a, const std::string& b, std::string* out);   \
  void Filters(const std::string& a, const std::string& b, uint64_t n,       \
               std::string* out);                                            \
  void Handles(const std::string& in, std::string* out);                     \
  void Blocks(const std::string& in, const std::string& target,              \
              std::string* out);                                             \
  std::string MakeBlock(const std::vector<std::string>& keys, int interval); \
  uint32_t TimeHash(const std::string& s);                                   \
  uint32_t TimeCrc(const std::string& s);                                    \
  uint32_t TimeVarints(const std::string& s);                                \
  std::string MakeFilters(const std::vector<std::string>& keys,              \
                          const std::vector<uint64_t>& blocks);              \
  std::string MakeLog(const std::vector<std::string>& records,               \
                      uint64_t before, uint64_t room);                       \
  void ReadLog(const std::string& log, uint64_t from, std::string* out);     \
  void Batch(const std::string& in, std::string* out);                       \
  void FileNames(const std::string& in, std::string* out);                   \
  uint32_t TimeLog(const std::string& record);                               \
  uint32_t TimeBatch(const std::string& batch);                              \
  uint32_t TimeBuild(const std::vector<std::string>& keys,                   \
                     const std::string& value);                              \
  uint32_t TimeFilters(const std::vector<std::string>& keys);                \
  uint32_t TimeWalk(const std::string& s);                                   \
  uint32_t TimeSeek(const std::string& s, const std::string& target);        \
  uint32_t TimeCompare(const std::string& a, const std::string& b);          \
  }
DECLARE(before)
DECLARE(after)
