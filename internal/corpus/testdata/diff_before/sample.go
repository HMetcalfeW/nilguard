package diffsample

type Item struct {
	Name string
}

func KeepBad(it *Item) string {
	return it.Name
}

func FixedBad(it *Item) string {
	return it.Name
}

func BecameBad(it *Item) string {
	if it == nil {
		return ""
	}
	return it.Name
}
